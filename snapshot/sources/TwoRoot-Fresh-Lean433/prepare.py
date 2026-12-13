from pathlib import Path
import sys,hashlib
Y=Path(sys.argv[1])
Q=Path('src/LeanPlayground/PerfectCuboid')
Q.mkdir(parents=True,exist_ok=True)
for raw in Path('upstream.sha256').read_text().splitlines():
    h,f=raw.split('  ',1)
    s=(Y/f).read_text()
    assert hashlib.sha256(s.encode()).hexdigest()==h,f
    if f=='PolyGenusOne.lean':
        for cmd in ['(hsq A h₁).map φ','(hsq B h₂).map φ']:
            old='convert '+cmd+' using 1\n'
            assert s.count(old)==1
            s=s.replace(old,old.rstrip()+' <;> try rfl\n')
    if f=='CongruentRank.lean':
        s=s.replace("ite_eq_right (Nat.not_even_iff_odd.mpr hk)","if_neg (Nat.not_even_iff_odd.mpr hk)")
    if f=='PolyQuadraticEdge.lean':
        s=s.replace('ite_eq_left (rfl : 4 = 4)','if_pos (rfl : 4 = 4)')
    (Q/f).write_text(s)
