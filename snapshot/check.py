#!/usr/bin/env python3
"""Read-only verification by default. No network access, no code execution."""
from pathlib import Path, PurePosixPath
from hashlib import sha256
import argparse, io, json, os, re, stat, zipfile

def require(cond,what):
    if not cond:
        raise SystemExit("Verification failed: "+str(what))
def digest(data):
    return sha256(data).hexdigest()
def safe(name):
    p=PurePosixPath(name)
    require(not (p.is_absolute() or ".." in p.parts or "\\" in name or ":" in name or not name or str(p)!=name), name)
    return Path(*p.parts)
def read_disk(p):
    require(not p.is_symlink() and p.is_file(),p)
    return p.read_bytes()
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--extract",type=Path,help="Unpack only into a NEW directory")
    dst=ap.parse_args().extract
    base=Path(__file__).resolve().parent
    require(not (base/'packages').is_symlink(),"symlink")
    lines=read_disk(base/'SHA256SUMS').decode('utf-8').splitlines()
    outer={}
    for line in lines:
        match=re.fullmatch(r"([0-9a-f]{64})  (.+)",line)
        require(match,line)
        h,name=match.groups()
        require(name not in outer,name)
        data=read_disk(base/safe(name))
        require(digest(data)==h,name)
        outer[name]=data
    manifest=json.loads(outer["PACKAGES.json"])
    require(len(manifest)==7,"number of archives")
    require(set(outer)=={"INDEX.md","README.md","REPORT.md","Overview.html","PACKAGES.json","check.py"}|{"packages/"+e["name"] for e in manifest},"outer members")
    files={}
    for item in manifest:
        name=item["name"]
        data=outer["packages/"+name]
        require(len(data)==item["size"] and digest(data)==item["sha"],name)
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            entries=archive.infolist()
            require(len(entries)==item["entries"]==len(item["files"]),name)
            require(sum(i.file_size for i in entries)<20_000_000,name)
            for entry in entries:
                path=safe(entry.filename)
                require(path.parts[0]==name[:-4] and len(path.parts)>=2,path)
                require(path not in files and not entry.is_dir(),path)
                require(stat.S_IFMT(entry.external_attr>>16) in (0,stat.S_IFREG),path)
                blob=archive.read(entry)
                require(digest(blob)==item["files"].get(entry.filename),path)
                files[path]=blob
        print("OK",name,item["entries"],"files",digest(data))
    print("PASS: hashes and CRCs of",len(manifest),"archives,",len(files),"inner files.")
    if dst is not None:
        require(not dst.exists() and not dst.is_symlink(),"Destination must not exist")
        dst.mkdir(mode=0o700,parents=False,exist_ok=False)
        for path,blob in files.items():
            target=dst/path
            target.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
            with target.open("xb") as f:
                f.write(blob)
            require(digest(read_disk(target))==digest(blob),path)
        print("Extracted to:",dst)
    print("This checks data integrity, NOT Lean proofs. See INDEX.md for the actual replay commands.")
if __name__=="__main__":
    main()
