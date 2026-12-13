from pathlib import Path
import subprocess, sys
import html as HTML


root=Path(__file__).absolute().parent
src=(root/'proof-zh.md').read_text()
css="""
:root {--ink:#15272a;--muted:#52666b;--accent:#165f50;--rule:#c8d7d6;--paper:#fffefa;}
*{box-sizing:border-box}
body{margin:0; background:#e9eeee; color:var(--ink);font-family:'Noto Serif CJK SC','Songti SC','STSong',serif;}
.sheet{position:relative;margin:20px auto;padding:15mm 18mm 16mm; width:210mm;min-height:296.5mm;background:var(--paper);box-shadow:0 2px 10px #0001}
header,footer{font-family:'Noto Sans CJK SC','PingFang SC',sans-serif;font-weight:500; font-size:11.5px; letter-spacing:.045em; color:var(--muted);display:flex;justify-content:space-between;align-items:center}
header{border-top:2px solid var(--accent);padding-top:8px;margin-bottom:22px}
footer{position:absolute;bottom:12mm;left:18mm;right:18mm;border-top:1px solid var(--rule);padding-top:8px}
header strong,footer strong{color:var(--accent);font-weight:700;}
main{font-size:15px;line-height:1.77;letter-spacing:.008em}
h1,h2,strong{font-family:'Noto Sans CJK SC','PingFang SC',sans-serif}
h1{font-size:28px;letter-spacing:.015em;line-height:1.35;margin:0 0 21px;font-weight:700}
h2{font-size:17px; color:var(--accent);line-height:1.45;letter-spacing:.02em;margin:22px 0 10px;font-weight:650}
h1+h2{margin-top:3px}
p{margin:0 0 11.5px;text-align:justify;}
blockquote{margin:17px 0 20px;background:#eef5f0;border-left:3px solid var(--accent);padding:13px 17px;font-size:1.02em}
blockquote p{margin:0;}
ul{padding:0 0 0 1.32em;margin:0 0 14px}
li{margin:5px 0}
li::marker{color:var(--accent)}
table{border-collapse:collapse;width:100%;font-size:.94em;margin-bottom:17px}
td,th{padding:7px 9px 7px 0;text-align:left;border-bottom:1px solid var(--rule);font-weight:450}
th{color:var(--accent);font-family:'Noto Sans CJK SC','PingFang SC',sans-serif;font-size:.95em;border-top:1px solid var(--rule);font-weight:650}
math{font-family:'Latin Modern Math','STIX Two Math','Cambria Math',math;font-size:1.11em;letter-spacing:0}
math[display=block]{display:block math;margin:14px 0;font-size:1.18em;max-width:100%;overflow-x:auto;overflow-y:hidden;padding-block:2px}
a{color:var(--accent);text-decoration-thickness:1px;text-underline-offset:3px;}
.sheet:first-child h1 {font-size:32px}
@media screen and (max-width:850px) {
 body{background:var(--paper)}
 .sheet{width:100%;min-height:0;padding:1.5rem 6vw;margin:0;box-shadow:none}
 header{margin-bottom:16px}
 footer{display:none}
 h1,.sheet:first-child h1{font-size:24px}
 main{font-size:16px!important}
 math[display=block]{font-size:1.06em}
 td,th{padding-right:6px;font-size:.86em}
}
@page {size:A4;margin:0}
@media print{
 body{background:var(--paper);print-color-adjust:exact;-webkit-print-color-adjust:exact}
 .sheet{margin:0;box-shadow:none;break-after:page;}
 .sheet:last-child{break-after:auto}
 math[display=block]{overflow:visible}
}
"""
sections=[]
blocks=src.split('<<<PAGE>>>')
for i,page in enumerate(blocks):
 body=subprocess.run(['pandoc','--from=markdown+tex_math_dollars','--to=html5','--mathml','--wrap=none'],input=page,text=True,stdout=subprocess.PIPE,check=True).stdout
 sections.append(f'<section class="sheet"><header><strong>数论　/　欧拉砖</strong><span>CONJECTURE E　 ·　 LEAN 4.36.0</span></header><main>{body}</main><footer><span>欧拉砖的棱不可能是素数幂</span><strong>{i+1:02}　/　{len(blocks):02}</strong></footer></section>')
doc='<!doctype html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>欧拉砖的棱不可能是素数幂</title><style>'+css+'</style></head><body>'+''.join(sections)+'</body></html>'
file=root/'EulerBrick-E.html'; pdf=root/'EulerBrick-E.pdf'
file.write_text(doc)
