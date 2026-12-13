#let ink = rgb("#172f32")
#let teal = rgb("#106154")
#let muted = rgb("#51696b")
#let rule = rgb("#bfd5d0")
#let serif = ("Libertinus Serif", "Noto Serif CJK SC")
#let faceSans = ("Noto Sans CJK SC", "Libertinus Sans")
#set document(title: "欧拉砖的棱不可能是素数幂", author: "私人研究稿", keywords: ("欧拉砖", "Lean 4", "Euler brick", "Matveev"))
#set text(font: serif, size: 12.8pt, lang: "zh", fill: ink)
#set page(
  paper: "a4", margin: (x: 19mm, top: 26mm, bottom: 23mm),
  header: [
    #line(length: 100%, stroke: 1.4pt + teal)
    #v(0.4mm)
    #text(font:faceSans,size:8.4pt,fill:teal,weight:"bold",tracking:0.45pt)[欧拉砖　/　CONJECTURE E]
    #h(1fr)
    #text(font:faceSans,size:8.4pt,fill:muted)[数论　·　Lean 4 形式化证明]
  ],
  footer: [
    #line(length: 100%, stroke: 0.45pt + rule)
    #v(0.3mm)
    #text(font:faceSans,size:8.2pt,fill:muted)[2026-12-13　/　研究稿　·　未公开]
    #h(1fr)
    #text(font:faceSans,size:8.5pt,fill:teal,weight:"bold")[#context counter(page).display("01 / 01",both:true)]
  ],
)
#set par(justify:true, leading: .98em, spacing: 1.10em)
#set block(spacing: 1.15em)
#set list(indent: 1em, body-indent: .45em, spacing: .56em)
#set heading(numbering:none)
#show heading.where(level:1): it => block(above:0pt,below:1.12em,sticky:true)[#text(font:faceSans,weight:"bold",size:22pt,fill:ink)[#it.body]]
#show heading.where(level:2): it => block(above:1.18em,below:.63em,sticky:true)[#text(font:faceSans,weight:"bold",size:14.0pt,fill:teal)[#it.body]]
#show strong: it => text(font:faceSans, weight:"bold", size: .96em, it.body)
#show quote.where(block:true): it => block(width:100%,inset:(x:12pt,y:10pt),fill:rgb("#edf5f2"),stroke:(left:2pt + teal),above:1.1em,below:1.1em)[#it.body]
#show link: set text(fill:teal)
#show link: underline.with(stroke:0.35pt + teal,offset:2pt)
#show math.equation.where(block:true): set text(size:13.9pt)
#show math.equation.where(block:true): set block(above:1.05em, below:1.05em)
#set table(
 stroke:(x,y)=>(bottom: .5pt + rule),
 fill:(_,y)=>if y==0 {rgb("#eaf3f0")},
)
#show table.cell.where(y:0): set text(font:faceSans,size:12pt,fill:teal,weight:"bold")
