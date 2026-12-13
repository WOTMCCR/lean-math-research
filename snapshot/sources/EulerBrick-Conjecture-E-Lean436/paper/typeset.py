from pathlib import Path
import sys,os,subprocess
sys.path.insert(0,'localtype')
import typst,fitz
pieces=[]
for i,src in enumerate(Path('proof-zh.md').read_text().strip().split('<<<PAGE>>>')):
 p=subprocess.run(['pandoc','--from=markdown+tex_math_dollars','--to=typst','--wrap=none'],text=True,input=src,capture_output=True)
 p.check_returncode()
 s=p.stdout.replace('];。',']。').replace('];、',']、').replace('];，',']，').replace('];）',']）')
 s=s.replace(r'#scale(x: 120%, y: 120%)[\(]','(').replace(r'#scale(x: 120%, y: 120%)[\)]',')').replace(r'#scale(x: 120%, y: 120%)[\[]','[').replace(r'#scale(x: 120%, y: 120%)[\]]',']')
 s=s.replace(r'\( mod med',r'\( upright("mod") med').replace('med mod med','med upright("mod") med')
 pieces.append(s)
Path('paper.typ').write_text(Path('style.typ').read_text()+'\n#pagebreak()\n'.join(pieces))
try:
 raw=typst.compile('paper.typ')
except Exception as e:
 print(str(e),getattr(e,'diagnostic',None));raise
Path('EulerBrick-E.pdf').write_bytes(raw)
d=fitz.open('EulerBrick-E.pdf')
print('pages',len(d),'bytes',len(raw))
for i,p in enumerate(d):
 blocks=[(round(b[1],1),round(b[3],1),b[4][:14]) for b in p.get_text('blocks') if 68<b[1]<784]
 print(i+1,len(blocks),blocks[:1],blocks[-2:])
 p.get_pixmap(matrix=fitz.Matrix(1.32,1.32),alpha=False).save(f'page{i+1}.png')
