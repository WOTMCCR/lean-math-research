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
= 欧拉砖的棱不可能是素数幂
<欧拉砖的棱不可能是素数幂>
若一个长方体的三条棱与三条面对角线都是正整数，就称它为#strong[欧拉砖]。本证明解决 yachi 在公开 Lean 项目里列出的 Conjecture E。不需要假定空间对角线是整数。

#quote(block: true)[
#strong[定理]　设 $a , b , c$ 是欧拉砖的三条棱。对任意素数 $p$ 和任意整数 $k gt.eq 0$，均有 $a , b , c eq.not p^k$。更强地，对于任意一条棱 $u$，若 $u$ 为偶数就将它除以二，否则不变；所得整数至少有两个不同的素因子。
]

== 两个恰好达到下界的例子
<两个恰好达到下界的例子>
#figure(
align(center)[#table(
  columns: 3,
  align: (col, row) => (left,left,left,).at(col),
  inset: 6pt,
  [棱长 $(a , b , c)$], [三条面对角线], [看第一条棱],
  [$(44 , 117 , 240)$],
  [$125 , med 244 , med 267$],
  [$44 \/ 2 = 2 dot.op 11$],
  [$(85 , 132 , 720)$],
  [$157 , med 725 , med 732$],
  [$85 = 5 dot.op 17$],
)]
)

第一例还说明，结论不能直接改为“面对角线不是素数幂”，因为 $125 = 5^3$。这里证明的是棱长的限制，不是完美长方体不存在。

== 为什么有限计算能够处理无限多种棱长
<为什么有限计算能够处理无限多种棱长>
假设某条棱等于 $p^k$。对包含这条棱的两个直角三角形分别分解，得到正指数 $m , s$。第一次递降证明 $p$ 为奇数，且 $s = m v$、$4 divides v$。写 $x = p^m$。这里分情况用的是 $x$，不是棱长，也不是素数 $p$ 本身。

- #strong[小底数。] 对 $3 lt.eq x lt.eq 1331$ 的每个奇数，找到一个矩阵周期，使矛盾对所有 $v$ 同时成立。Lean 内核复核全部 665 份证书。
- #strong[大底数。] 从同一个递推数列向两个方向估计。一方面，模 $x^8$ 展开迫使 $x^8 < 226800 v$。另一方面，显式对数下界给出 $2 v < 10^15 (log x)^2 (1 + log (2 v))$。两者在 $x gt.eq 1333$ 时互斥。

这两部分刚好覆盖所有可能的 $x$。搜索程序只提供小底数的证书，证明本身不要求相信搜索或浮点计算。文中的主定理、加强结论和两个边界例子都已在 Lean 4 中证明。复核入口见末页，全文以 $log$ 表示自然对数。

#pagebreak()
= 从三条棱到一个整数方程
<从三条棱到一个整数方程>
== 1　分离两个指数
<分离两个指数>
设 $a = p^k$，且 $d^2 = a^2 + b^2 , med e^2 = a^2 + c^2 , med f^2 = b^2 + c^2$。从 $(d - b) (d + b) = p^(2 k)$ 得 $d - b = p^i$、$d + b = p^(2 k - i)$，两因子严格有序，故 $i < k$。对 $e - c$ 与 $e + c$ 同理得 $j < k$，且

$ 2 b = p^i (p^(2 (k - i)) - 1) , #h(2em) 2 c = p^j (p^(2 (k - j)) - 1) . $

若 $i = j$，则 $b = c$，迫使 $f^2 = 2 b^2$，由奇偶递降不可能。交换 $b , c$ 后可设 $i < j$。令 $m = j - i , med s = k - j , med P = p^(2 m) , med Q = p^(2 s)$。由 $2 b$、$2 c$ 都被 $p^i$ 整除，第三个平方式说明 $p^(2 i) divides (2 f)^2$，故 $F = 2 f \/ p^i$ 是整数。于是

$ (P Q - 1)^2 + P (Q - 1)^2 = F^2 . #h(2em) upright("(E)") $

这是 yachi 原先的归约。本证明要排除的是所有 $m , s gt.eq 1$，而非先固定 $k$ 再逐个测试。

== 2　广义佩尔方程的终点
<广义佩尔方程的终点>
置 $Y = lr(|F|) , med Z = (P + 1) Q - 2$。将 \(E) 乘以 $P + 1$ 得

$ (P + 1) Y^2 - P Z^2 = (P - 1)^2 . #h(2em) upright("(1)") $

当 $Y > P - 1$ 时，令 $z = lr(|Z|)$。由 \(1) 有 $z > Y$，并且

$ ((2 P + 1) Y)^2 - (2 P z)^2 = Y^2 + 4 P (P - 1)^2 > 0 . $

所以 $Y prime = (2 P + 1) Y - 2 P z$ 严格介于 $0$ 与 $Y$ 之间。配上 $Z prime = (2 P + 1) z - 2 (P + 1) Y$，得到 \(1) 的新解。反复递降必至 $1 < Y lt.eq P - 1$，因为若 $Y = 1$，则 $Z^2 = 3 - P < 0$。

此时 $P divides (Y - 1) (Y + 1)$。两因子之差为 2、$P$ 为素数幂，故 $P$ 至少整除 $2 (Y - 1) , 2 (Y + 1)$ 之一。除 $Y = P - 1$ 外只余 $2 Y = P plus.minus 2$。当 $P = 4 , 9$ 时这不给新候选。若 $P gt.eq 16$，代回分别得到

$ (2 Z)^2 = P^2 + P + 16 , #h(2em) (2 Z)^2 = P^2 - 7 P + 8 . $

前者在 $P^2$ 与 $(P + 1)^2$ 之间，后者在 $(P - 4)^2$ 与 $(P - 3)^2$ 之间，均不可能。终点必是 $Y = P - 1 , med lr(|Z|) = P - 1$。

#pagebreak()
= 同一个递推锁住指数和余数
<同一个递推锁住指数和余数>
== 3　先得整除，再确定唯一正轨道
<先得整除再确定唯一正轨道>
逆转刚才的递降，使用行列式为 1 的矩阵

$ A = mat(delim: "(", 2 P + 1, 2 P; 2 (P + 1), 2 P + 1) . $

终点两坐标都是 $P - 1$ 的奇倍数，逆推仍然如此，因为 $A$ 模 2 是单位矩阵，取绝对值也不影响奇偶性。于是 $z - Y$ 是 $2 (P - 1)$ 的倍数。由 $Z prime + z = 2 (P + 1) (z - Y)$ 知 $Z equiv plus.minus (P - 1) med \( upright("mod") med 4 (P + 1) (P - 1) \)$。代回初始的 $Z = (P + 1) Q - 2$，若取负号，约化到模 $P + 1$ 便得 $- 2 equiv 2$，即 $P + 1 divides 4$，不可能。取正号，利用 $Z - (P - 1) = (P + 1) (Q - 1)$，得到

$ 4 (P - 1) divides Q - 1 . $

这排除 $p = 2$。对奇素数，$P - 1 divides Q - 1$ 先给出 $m divides s$（指数带余除法），于是 $s = m v$。又 $P equiv 1 med \( upright("mod") med 4 \)$，故 $(P^v - 1) \/ (P - 1) equiv v med \( upright("mod") med 4 \)$，即 $4 divides v$。

将 \(1) 两坐标除以 $P - 1$，得正解 $(u , w)$ 满足 $(P + 1) u^2 - P w^2 = 1$。所有正解都是 $(u_n , w_n)^(sans(T)) = A^n (1 , 1)^(sans(T))$。理由是：若 $u > 1$，则 $w > u$，由 $P (w - u) (w + u) = u^2 - 1$ 得 $u gt.eq 2 P + 1$。此时 $A^(- 1) (u , w)^(sans(T))$ 第一项严格下降且为正；第二项也为正，因为

$ P ( (2 P + 1)^2 w^2 - 4 (P + 1)^2 u^2 ) = (P + 1) u^2 - (2 P + 1)^2 > 0 . $

递降至 $(1 , 1)$ 后逆推即得。于是某个 $n gt.eq 0$ 满足

$ (P - 1) w_n = (P + 1) P^v - 2 . #h(2em) upright("(2)") $

== 4　轨道下标只能落在一条等差数列中
<轨道下标只能落在一条等差数列中>
递推给出 $w_n gt.eq (2 P)^n$，故 $n < v$，否则 \(2) 左边至少为 $2 (P - 1) P^v$。模 $P + 1$ 时 $w_n equiv (- 1)^n$，而 \(2) 要求 $- 2 w_n equiv - 2$，排除奇数 $n$。模 $P$ 时 $u_n equiv 1$、$w_n equiv 2 n + 1$，故 $P divides 2 n - 1$。由 $P equiv 1 med \( upright("mod") med 4 \)$ 和 $n$ 为偶数，$(2 n - 1) \/ P$ 是正的、模 4 余 3 的整数。所以

$ n = (3 P + 1) \/ 2 + 2 P j , #h(2em) j gt.eq 0 . $

#pagebreak()
= 665 份证书，一次排除全部指数
<份证书一次排除全部指数>
== 5　每个小底数只需有限次模运算
<每个小底数只需有限次模运算>
令 $x = p^m$，故 $P = x^2$。记 $n_0 = (3 P + 1) \/ 2$，且 $n = n_0 + 2 P j$。如果能找到正整数 $t , q , e$，其中 $q > 1$，满足

$ A^(2 P t) equiv I , #h(2em) P^(4 e) equiv 1 med \( upright("mod") med q \) , $

并且对每个 $0 lt.eq r < t$ 都有

$ ( (P - 1) w_(n_0 + 2 P r) + 2 )^e equiv.not (P + 1)^e med \( upright("mod") med q \) , $

就不可能有 \(2)。事实上，取 $r = j med upright("mod") med t$，第一项保证 $w_n$ 与表中对应项同余。因 $4 divides v$，将 \(2) 两边加二再取 $e$ 次幂，所得恰与最后一式相反。#strong[无需 $q$ 为素数，无需 $t$ 是最小周期，也无需先限制 $v$ 的大小。]

#quote(block: true)[
#strong[一份可手算的证书]　当 $x = 3$ 时，$P = 9$、$n_0 = 14$。取 $(t , q , e) = (1 , 13 , 3)$。模 13 时 $A = mat(delim: "(", 6, 5; 7, 6)$，有 $A^3 = I$，故 $A^18 = I$、$w_14 = w_2 = 12$。另有 $9^12 = 1$。然而 $(8 dot.op 12 + 2)^3$ 余 5，$10^3$ 余 12。只此一次不等就排除了这个底数的全部指数。
]

== 6　覆盖范围如何验证
<覆盖范围如何验证>
把 $x$ 写为 $2 i + 3$，$0 lt.eq i < 665$，就穷尽了从 3 到 1331 的奇数。这个集合甚至包含并非素数幂的数。表由程序搜索得到，验证用 Lean 中证明正确的二进制矩阵幂与模幂运算完成。

#figure(
align(center)[#table(
  columns: 2,
  align: (col, row) => (left,right,).at(col),
  inset: 6pt,
  [检查量], [精确结果],
  [覆盖的奇数],
  [665],
  [所有周期内的余数类总计],
  [916],
  [周期参数 $t = 1$ 的行数],
  [596],
  [最大 $t$ 与最大 $q$],
  [21 和 2,403,263],
)]
)

Lean 的表项检查使用内核归约。独立的 Python 复算不调用搜索器，直接将矩阵各项相乘，得到相同覆盖。之后只需处理 $x gt.eq 1333$。

#pagebreak()
= 大底数迫使指数异常大
<大底数迫使指数异常大>
== 7　四阶提升，不需除以不可逆的分母
<四阶提升不需除以不可逆的分母>
令 $r = 2 n + 1$，定义以下整系数多项式：

$ T (P , r) =  & 5040 r + 840 P r (r^2 - 1)\
 & + 42 P^2 r (r^2 - 1) (r^2 - 9)\
 & + P^3 r (r^2 - 1) (r^2 - 9) (r^2 - 25) . $

由 $w_0 = 1 , med w_1 = 4 P + 3$ 和 $w_(n + 2) = (4 P + 2) w_(n + 1) - w_n$，两步归纳得到 $5040 w_n equiv T (P , 2 n + 1) med \( upright("mod") med P^4 \)$。验证只需把 $T$ 中的 $r$ 分别换成 $r , r + 2 , r + 4$，代入同一个递推，误差是 $P^4$ 的整数倍。

又由 \(2) 及 $v gt.eq 4$，有 $w_n equiv 2 (1 + P + P^2 + P^3) med \( upright("mod") med P^4 \)$。第 4 节给出 $2 n - 1 = P a$。用此式代换 $r = 2 + P a$，把 $T - 10080 (1 + P + P^2 + P^3)$ 乘以

$ 360 - 660 P + (943 - 360 a) P^2 . $

展开后舍去含 $P^4$ 的项，得 $5040 [360 P a - 360 P - 150 P^2 - 133 P^3]$。因 $P$ 为奇数，可消去 16，却没有把可能与 $P$ 不互素的 3、5、7 除掉。故

$ P^4 divides D , #h(2em) D = 315 [ 360 (2 n - 1) - 360 P - 150 P^2 - 133 P^3 ] . $

== 8　从整除变成实数下界
<从整除变成实数下界>
$D$ 为奇数，绝不会是 0。又因 $P = x^2 > 10^6$，有 $315 (360 + 360 P + 150 P^2 + 133 P^3) lt.eq 315 dot.op 1003 P^3 < P^4$，故 $D > - P^4$。结合整除性，必须 $D gt.eq P^4$。于是

$ x^8 = P^4 lt.eq D < 226800 n < 226800 v . $

这一步已足以排除所有 $k lt.eq 4 dot.op 10^19$ 的素数幂棱，因为 $k = i + m + s$、$s = m v$，且 $1333^8 \/ 226800 > 4 dot.op 10^19$。但仍需排除无限尾部。

#pagebreak()
= 实对数下界排除无限尾部
<实对数下界排除无限尾部>
== 9　构造一个非常接近 1、但不等于 1 的乘积
<构造一个非常接近-1但不等于-1-的乘积>
置 $y = sqrt(x^2 + 1)$、$alpha = x + y$、$beta = y - x = alpha^(- 1)$，仍记 $r = 2 n + 1$。用矩阵递推直接归纳得 $alpha^r = y u_n + x w_n$、$beta^r = y u_n - x w_n$。令

$ gamma = frac(x^2 - 1, 2 x (x^2 + 1)) , #h(2em) R = alpha^r x^(- 2 v) gamma . $

相减并代入 \(2)，得到

$ 1 - R = frac(4 x - (x^2 - 1) beta^r, 2 x (x^2 + 1) x^(2 v)) . $

因 $0 < beta < 1 \/ x$、$r gt.eq 1$，分子严格介于 0 与 $2 x (x^2 + 1)$ 之间。因此 $R eq.not 1$，且 $log lr(|R - 1|) lt.eq - 2 v log x$。非零条件就在这里验证。

== 10　显式 Matveev 定理的每一项
<显式-matveev-定理的每一项>
三个正数 $alpha , x , gamma$ 均在实数域 $K = bb(Q) (y)$ 中，次数 $d lt.eq 2$。记 $L = log x$ 和 $H (z) = d thin h (z)$，其中 $h$ 是绝对对数高度。这里的次数是数域对有理数域的次数：$y$ 满足二次方程 $y^2 - (x^2 + 1) = 0$，所以无需假设这个方程不可约。由高度的加法、乘法、倒数、幂不等式，

- $H (x) lt.eq 2 L$，且 $H (x^2 plus.minus 1) lt.eq 2 log 2 + 4 L lt.eq 6 L$。
- $2 H (y) = H (x^2 + 1)$，故 $H (alpha) lt.eq 2 log 2 + 2 L + 3 L lt.eq 8 L$。
- $H (gamma) lt.eq 6 L + H (2) + H (x) + 6 L lt.eq 16 L$。

又 $lr(|log z|) lt.eq H (z)$ 对这三个正数成立。因此可取高度参数 $(8 L , 2 L , 16 L)$，它们也都大于 0.16。指数为 $(r , - 2 v , 1)$，由 $n < v$ 可取 $B = 2 v$。代入 Matveev 实数版，使用 $C_3 = 1.4 dot.op 30^6 dot.op 3^4.5 < 3 dot.op 10^11$ 和 $d^2 (1 + log d) lt.eq 8$，得到

$ log lr(|R - 1|) > - 10^15 L^3 (1 + log (2 v)) . $

这里 $8 dot.op 2 dot.op 16 = 256$，且 $3 dot.op 10^11 dot.op 8 dot.op 256 < 10^15$。和第 9 节比较，再除以 $L > 0$，得到 $2 v < 10^15 L^2 (1 + log (2 v))$。

#pagebreak()
= 两个界不相容
<两个界不相容>
== 11　只用有理常数收尾
<只用有理常数收尾>
对 $x gt.eq 1333$，以 $log t lt.eq t - 1$ 分别作用于 $x \/ 256$ 和 $2 v \/ x^8$。因 $log 2 lt.eq 1$，可得

$ L lt.eq x \/ 256 + 7 lt.eq x \/ 100 , #h(2em) 1 + log (2 v) lt.eq 2 v \/ x^8 + 8 L . $

故第 10 节右边满足

$ 10^15 L^2 (1 + log (2 v)) lt.eq frac(2 dot.op 10^11 v, x^6) + 8 dot.op 10^9 x^3 < 2 v . $

最后一步：第一项小于 $v$，因为 $x^6 > 2 dot.op 10^11$。第二项也小于 $v$，因为 $x^5 > 1 thin 814 thin 400 thin 000 thin 000 thin 000$ 且 $x^8 < 226800 v$。这与第 10 节严格相反，故 \(E) 无正指数解，定理的第一部分得证。

== 12　偶数棱减半后仍不是素数幂
<偶数棱减半后仍不是素数幂>
若某条棱为 $2 p^k$ 且 $p = 2$，已经矛盾。若 $p$ 为奇素数，则这条棱的平方模 8 余 4，另外两条棱都必须为偶数，否则面对角线的平方模 8 余 5。于是三条棱与三条面对角线均为偶数，约去二后仍是欧拉砖，却有棱长 $p^k$，矛盾。结合 $k = 0$ 排除的 1，得到第一页的加强结论。两个边界例子也已形式化验证。

== 复核与范围
<复核与范围>
- 命题来源：#link("https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/README.md#what-is-still-open")[yachi 的公开问题清单] 与 #link("https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/BrickPrimePower.lean")[原方程归约]。另逐字核对 #link("https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/Wikipedia/EulerBrick.lean")[Formal Conjectures 的欧拉砖定义]。
- 外部依赖：#link("https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Statement.lean#L75-L85")[Matveev 形式化的实数版]，直接从锁定的源码编译，没有把对数下界作为公理。
- 核验入口：证据包内的 #strong[verify.sh]、#strong[ConjectureE.lean] 和 #strong[Sharp.lean]。Lean 4.36.0 核验，经公理审计，仅依赖 propext、Classical.choice 和 Quot.sound。这里不作全球优先权认定，亦没有给出完美长方体存在性问题的答案。
