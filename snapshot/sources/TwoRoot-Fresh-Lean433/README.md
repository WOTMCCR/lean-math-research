# 多项式长方体：两根边与射影四点下界

**结论。** 设 K 为任意域，K[X] 中非零 a,b,c 的三组两平方和、三平方和都是非零平方，且 a,b,c 不是同一多项式的常数倍。若特征不是 2，则没有一条边可写成 α(X−r)ʲ(X−s)ᵏ，也没有一条边在代数闭包中只有至多两个不同的仿射零点。这里 j,k 任意非负，r≠s，α≠0，不要求边互素。

更强地，把三边和体对角线 g（g²=a²+b²+c²）都齐次化至 D=max(deg a,deg b,deg c)，每个在代数闭包的射影直线各有**至少四个**不同零点。次数小于 D 时才把无穷远点计作一个。**不含面对角线**，也不声称这个下界能取到。

对应 [yachi/lean-playground 的第 15 项末问](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/README.md#L734) 和 [PolyTwoRootGeneral.lean](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/PolyTwoRootGeneral.lean)。上游已证明特征零的两根情形，指出正特征尚未解决；四点的射影换元也未形式化。本包将系数障碍改成一个不依赖特征零的证明，并补齐射影形式、域扩张与两种边界。本题是原项目在已有 Lean 命题旁提出的开放扩展，不是把 CharZero 原命题当作空缺。

## 先分清“两根”是什么意思

1. **完全分裂，只含两个不同一次因子。** `PerfectCuboid.split_two_iff_char_two` 证明：给定域 K，存在具有这种边的非退化、非成比例长方体，当且仅当 K 的特征为 2。特征 2 的例子是 (X(X−1),1,X)，见 `Boundary.lean`。
2. **只数基域看得见的根，不假定分裂。** 此时奇特征也可以。上游的 𝔽₅ 例 (X⁶−1, X+X⁵, 2(X⁶+1)) 的第一条边恰好只在 ±1 处有 𝔽₅ 根，但它并不完全分裂。`PerfectCuboid.rational_two_five` 对同一例子直接检验了这些区别。
3. **数几何根。** 一个非零多项式在代数闭包中完全分裂。由 `Projective.geometric_four`，即使无穷远点是根，仍至少有三个不同的有限几何根。

## 证明主线

### 1. 三组因式分解给出至多七项（沿用上游）

仿射换元归一化 a=κXʲ(X−1)ᵏ。若 f²=b²+c²，对 y=b,c,f 各有 z²=a²+y²。于是

    (z−y)(z+y)=a²,
    4y²+2a²=(z−y)²+(z+y)².

故右边是两个常数乘 T(i,l)=X^(2i)(X−1)^(2l)，下标之和等于 (2j,2k)。若下标本身是中心，则 y 平行于 a；由上游的平行性判据和非退化性可推出所求。否则，b,c 两式相加再减 f 式，得到三对镜像项和系数 −2κ² 的中心项之间的关系。每对系数之积为 κ⁴。合并相同下标后，若不是三对完全重合，则每侧至多两项相消；一侧消掉时镜像侧也消掉。三对完全重合时，支持落在一条三点线上，按可区分这三点的坐标取最小项，其首项不能消掉。

### 2. 三个方向同时约束支持（Sparse.lean）

核心定理 `Hexagon.sparse`：若至多 7 个不同下标构成关于 (j,k) 的中心对称集合，包含中心，且**每个**系数都非零，那么这些项的和在任何特征非二的域上都不是零多项式。它不要求镜像系数的数值相等或乘积固定。注意它只排除该支持上所有系数非零的关系，不能不加限定地改称线性无关。

反设其和为零。分别在 0、1 处取最低阶项，在 ∞ 处取最高次项，则最小 i、最小 l、最大 i+l 各至少出现两次。镜像给出另三面。记两坐标及其和的最小、最大值为 u,U；v,V；w,W。每个最小面上有两个不同点，故

    u+v < w < min(u+V,U+v).

因此每一对相反面至少包含 4 点。任意两对相反面的点集必交，否则超过 7。利用镜像选择低面，并用刚才的严格不等式排除错误交角，迫使 (u,V)、(u,w−u)、(w−v,v) 及三个镜像全在支持内。六点互异，与中心恰好用尽七点。

### 3. 三个边长必须在 K 中为零

令 A=U+v−w，B=u+V−w，C=w−u−v，均为正整数。除去公共因子 T(u,v)，七个实际指数对依次为

    (0,2(B+C)), (0,2C), (2C,0), (2(A+C),0),
    (2(A+C),2B), (2A,2(B+C)), (A+C,B+C).

只看常数项与一次项。若前两项系数为 P,Q，则 P+Q=0，−2(B+C)P−2CQ=0。因 2P≠0，得 B=0（在 K 中）。交换 X 与 1−X 得 A=0。最高次和次高次只涉及第 5、6 项，同理得 C=0。形式化时还逐项检查了中心项不会干扰这三个比较。

特征零已矛盾。正特征 p 时 p 同时整除 A,B,C。把三者同时除以 p，原式就是新式作代入 X↦Xᵖ，因为 (X−1)ᵖ=Xᵖ−1。此代入在多项式环上单射，因而新式仍为零，正整数 A 严格递减，矛盾。这里**没有对域元素开 p 次根**，不要求 K 完美。`Hexagon.chain_ne_zero` 直接以正整数良基归纳实现下降。

### 4. 射影四点

先到代数闭包；成比例性可由常数倍关系的首项系数下降到 K。若边次数 <D，则三处有限根加 ∞ 已够。若次数为 D，取它的任一根 r，对全部三边同时做

    p(X) ↦ Xᴰ p(r+1/X).

对平方和用统一的 2D 反转，对七条长度则用统一的 D，保留原非退化和非成比例条件。新边的 0 处不是根；每个有限根 t 都给出原边一个不等于 r 的根 r+1/t，且映射单射。新边至少三个有限根，原边至少四个。`Mobius.lean` 的 `roots_bound` 检查了此处度数和例外点。换边及 (a,b,c)↦(g,ib,ic)（i²=−1）给出另外三项，`Projective.lean` 的 `geometric_four` 在原域任意的条件下同时陈述四项。

## 如何复验

- 固定 Lean 4.33.1、[mathlib4](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) 和 [上游 yachi](https://github.com/yachi/lean-playground/tree/fa9f1abf44db835b54667120a3c545a7eb2c30e7)，见 lock/。准备两个指定提交的检出，在 mathlib 目录运行 `lake exe cache get` 取得匹配缓存。需 Bash、Python 3 和 Lean 的 lake/leanchecker。
- 在本包目录执行 `bash verify.sh /path/to/mathlib4 /path/to/lean-playground`。如要对 Answers 的整个进口闭包从头重放，使用 `FRESH=1 bash verify.sh /path/to/mathlib4 /path/to/lean-playground`。验证脚本不会修改 yachi 源码；每次在 out/ 新建空目录。
- 上游使用更晚的工具链。脚本逐一核对 10 个原文件的 SHA-256，`prepare.py` 只在临时副本给 PolyGenusOne 的两处 convert 补 rfl，并将 CongruentRank、PolyQuadraticEdge 中的 ite_eq_right/left 改为相应的 if_neg/if_pos。原始 PolyCharP、PolyTwoRootGeneral 都不改。改后十个文件和生成的 TwoRoot.lean 由 `prepared.sha256` 再校一次。
- `bridge.py` 从校验过的原始文件抽取原支持约化、换元、平行性、对角线置换，生成 TwoRoot.lean；把原 CharZero 限制改为 (2:K)≠0，**用独立的 Sparse.lean 取代原来依赖 CharZero 的核心**。这不是用特征零定理给正特征代换。要看全部证明，运行后打开 out/check.*/TwoRoot.lean。自写核心只依赖 Mathlib 的若干子模块。
- 新的六个模块为 Sparse、Boundary、TwoRoot、Mobius、Projective、Answers。38 次 `#print axioms`（含最终三项复查），只允许 propext、Classical.choice、Quot.sound。没有用原题占位、sorry、admit、native_decide 或额外公理。模块日志见 logs/；哈希清单见 SHA256SUMS。

## 范围与查重

本包只回答 #15 末段的两根问题；不声称解决 #15(a) 的 𝔽₃、𝔽₁₁、𝔽₁₉ 存在性，#15(b) 的族，#15(c) 的一般复曲线问题，或整数完美长方体。2026-12-12 以 two-root edge / polynomial cuboids / positive characteristic、题目仓库、Stoll–Testa 等检索，没有在所查结果中找到同一任意奇特征结论，**不等于首证认定**。另有 [Sato 于 12 月 9 日的预印本](https://hexagonmath.org/2612.00964v1) 声称对复数情形给出更广的低亏格曲线分类；该站标明尚未经人类核验，且该复几何论证不替代这里的正特征证明。

本版额外留存两次不同空目录的干净复建（`logs/first.log`、`logs/second.log`，仅把日志最后的工作目录前缀删去）。两次均从上游原始十个文件准备，六个证明模块各自重放成功。首次又经 `leanchecker -v --fresh Answers` 从空环境重放整套导入闭包，包括完整 Mathlib；可用 `FRESH=1 bash verify.sh <mathlib> <lean-playground>` 复现。这是对同一套源代码的复验，不是另一套数学证明。
