# Eisenstein 族点的阶：证明与核验

**结论。** [yachi/lean-playground 固定版本第 13 项](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/README.md#L732) 中关于族点阶数的子问题：族点在 ℚ(b,c) 上有无限阶。更强地，**每一对互异正有理数 b,c** 特化后仍有无限阶。两平方根的符号可以任选。原点可以选任一无穷点、a=0 上任一点、或 a=−(b+c) 上任一点（存在时）。不要求 b²+bc+c² 是平方。另证每个固定的 Eisenstein 对 b:c 都有无限多种不同比例的整数 Eisenstein 砖。此结论**不**解决 A₃ 完美盒是否存在。

[原 Lean 文件](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/LatticeBox.lean#L257) 已定义 famA、famD 并证明了 family_identity，头部文字仍把无限阶列为开放，**没有提供准确表述无限阶的 Lean 定理占位**。本包明确给出双有理变换、原点、符号、曲线群与无限阶命题。2026-12-12 以题名、关键词、族公式及模型检索，未找到该点阶数的精确先例；这不是优先权认证。仅为私有研究材料，未投稿。

## 如何核查

- `Eisenstein.lean` 是唯一的主证明文件，仅依赖 mathlib。Lean 4.33.1（819816b2e0a3bf405af45ae5c7af2491d8f5bee6），mathlib4 0df444a360eaa60ab8c11dca51a86af692955474。源于使用 Lean 4.35.0 的原项目，但这里在 4.33.1 原封不动编译了相关文件。
- `Original.lean` 直接导入未经修改的 LatticeBox.lean（校验 SHA-256），调用实际的 PerfectCuboid.Lattice.family_identity，按自然数减法所需的 0<c<b 处理强制转换，并证明原 famA/famD 与所写正根组成的点有无限阶。原项目不随包分发。
- 两份分别 86 和 9 行 `#print axioms` 审计，都只含 propext、Classical.choice、Quot.sound 中若干项。主证明和桥接均按 warnings-as-errors 核验，内核重放结果见 logs。源文件扫描不能替代内核检查。
- 复现需要 bash、Python 3、已能运行 Lean 4.33.1 的固定 mathlib 工作区（先 `lake exe cache get`），以及上述源码版本。不要求编译整个 yachi 仓库。

```bash
git clone https://github.com/leanprover-community/mathlib4
git -C mathlib4 checkout 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib4 && lake exe cache get)
git clone https://github.com/yachi/lean-playground
git -C lean-playground checkout fa9f1abf44db835b54667120a3c545a7eb2c30e7
FRESH=1 bash verify.sh mathlib4 lean-playground
```

`FRESH=1` 额外对主文件依赖闭包从空环境重放（耗时更长）。脚本只在包内创建临时输出目录；请保留 lock、logs、SHA256SUMS。若只核验主证明，可在固定 mathlib 仓库运行 `lake env lean -DwarningAsError=true /绝对路径/Eisenstein.lean`。

## Lean 命题与界限

1. `Eis.forward`、`Eis.left_inv`、`Eis.right_inv` 在指定开集验证双向有理公式；`Eis.homogeneous`、`Eis.origin` 验证齐次方程和选定无穷点；`Eis.Good.smooth` 证 Weierstrass 模型判别式不为零。使用的是 Mathlib 的 nonsingular point 群，而非另行约定的“阶”。
2. `Eis.Nice.identify` 验证所给两个正号的点在模型上恰为 −3P。这个等式本身不是无限阶证明。`Eis.Generic.no_multiple`、`Eis.rational_no_multiple` 分别断言在函数域和每个指定有理特化上，对任意正整数 n 都有 n•(−3P)≠0。
3. `Eis.Generic.family_has_infinite_order` 与 `Eis.rational_family` 合并得到 `InfiniteAt b c (fa b c) (fr b c) (fs b c)`：两个平方方程成立，并存在模型上有给定 X,Y 坐标的 Q，满足 ∀ n:ℕ, 0<n → n•Q≠0。任一坐标点的唯一性由 `Eis.At.eq` 保证。`Eis.Upstream.family_point` 直接连接原仓库的自然数表达式。
4. `Eis.normalize`、`Eis.normalized_unique`、`Eis.model_injective`、`Eis.model_surjective` 验证原两圆锥交每个射影点的正规化和全体点与模型的双射，含分母消失处。`Eis.all_chart_eq`、`Eis.at_infinity` 核对四张图的坐标和无穷点取值。`Eis.modelAddEquiv` 经双射从 Mathlib 传递已验证的群律；`Eis.C.origin_eq_zero` 和 `Eis.C.nsmul_model` 检查原点和倍法。这里没有另行形式化概形同构或用除子类群比较两个独立的群律。
5. **直接在原射影点群 C 上的无限阶命题**：`Eis.Generic.projective_order`、`Eis.rational_projective_order` 都是对每个正 n 证明 n•familyPoint≠0。`Eis.Upstream.exact_projective_order` 直接写成 n•originalPoint≠0，原文件中的 famA/famD 和正根逐项出现。`Eis.projective_relative` 对任意根号选择和任意上述原点 p 证明 n•(F−p)≠0，`Eis.Upstream.every_obvious_origin` 给出原正号版本。
6. `Eis.infinitely_many_edges` 对每对互异正有理 b,c 证明有无穷多个正有理数 a 使两平方成立。`Eis.Upstream.infinitely_many_shapes` 使用原定义 IsEisensteinBrick；条件是正整数 b≠c、b²+bc+c² 是平方。它证明满足 ∃ x,t∈ℕ, t>0 且 (x,bt,ct) 是砖的比例 x/t 有无限多个，因而并非把一个砖按比例放大。`Eis.Upstream.five_three` 特化 b:c=5:3。

## 纸笔证明

写圆锥交 C: r²=a²+ab+b²，s²=a²+ac+c²。选 [a:r:s:z]=[1:1:1:0] 作原点。置

```text
V=2a+2r+b, W=2a+2s+c, X=VW
Y=V(X+3c²)−(b−c)X = W(X+3b²)+(b−c)X
A₀=4b²−2bc+4c², B=3bc
E: Y² = X(X²+A₀X+B²)
```

这是因为 V(V−4a−2b)=3b²，W(W−4a−2c)=3c²。于是 (Y+(b−c)X)(Y−(b−c)X)=X(X+3b²)(X+3c²)。反之在 X(X+3b²)(X+3c²)≠0 时，取 V=(Y+(b−c)X)/(X+3c²)、W=(Y−(b−c)X)/(X+3b²)，再令 a=(V²−2bV−3b²)/(4V)，r=(V−b)/2−a，s=(W−c)/2−a。齐次式用 b,c 替换成 bz,cz 后输出 [zX:Y:z³]；选定原点映到 [0:64:0]。E 的判别式为 20736 b⁴c⁴(b−c)²(b²+bc+c²)。

取 P=(bc,2bc(b+c))。设 T=9b²+14bc+9c²，H=9b⁴+76b³c+86b²c²+76bc³+9c⁴。上游给出的 A=famA，D=famD，r=R/D、s=S/D，用其 family_identity 两个根 R,S，a=A/D。代入得

```text
V=b(b+3c)T/((b−c)²(3b+c)), W=c(3b+c)T/((b−c)²(b+3c))
X=bcT²/(b−c)⁴, Y=2bc(b+c)TH/(b−c)⁶.
```

根据切线和弦线公式，这一对坐标恰等于 −3P。下面只须证 P 不是挠点。

**极点判据。** 对整环 R 到特征零域 K 的单射与 ρ:R→𝔽₂，将形如 u/v（ρ(u)=1，ρ(v)=0，v≠0）的值称为极点。极点不等于 0、1，且对乘法封闭。横坐标 t 倍点后的值为

```text
Dbl(t) = (t²−B²)²/[4t(t²+A₀t+B²)].
```

若 A₀、B 来自 R，t=u/v 是极点，Dbl(t)/t 同样是极点：分子 (u²−B²v²)²，分母 4u²(u²+A₀uv+B²v²)，后一括号余数是 1，分母非零。故持续倍点的任两不同项横坐标的后项/前项不可能为 1。有限阶点的 2ⁱ 倍必重复，矛盾。

**函数域。** 在 R=ℤ[b,c] 上取 ρ 为 (b,c)=(2,1) 后模 2。直接计算

```text
X(2P)=4b²c²/(b+c)²
X(3P)=bcT²/(b−c)⁴
X(4P)=(L/M)²
L=(b+3c)(3b+c)(3b²+2bc+3c²)
M=4(b+c)(5b²+6bc+5c²).
```

L 的余数为 1，而 M 为 0，且 M 在有理函数域中非零，故 4P 的横坐标满足判据。此处是在函数域本身证明，并非把一个特例外推。

**所有互异正有理特化。** 按 b/c 的最简分数把 b,c 同比缩放到互素正整数，用缩放后的横坐标并同样套用倍点判据（`Eis.use_cert` 直接验证齐次倍点律）。以下以 b,c 记互素整数。

- 奇偶不同，仍用 4P。若同奇且 4∣b+c，用 X(2P)=(bc/((b+c)/2))²。
- 同奇且 8∣b−c，写 b−c=8k≠0。X(3P)=bc(18k²+bc)²/(4k⁴)，是极点。
- 剩下 b=u+2r、c=u−2r，u,r 是奇整数。L/M=[(u²−r²)(u²+2r²)]/[u(u²+r²)]。上下同时除 2 后分子非零偶数、分母奇数。于是 X(4P)=U/V 也有此形式。再倍一次，分子 (U²−B²V²)² 奇，分母 4UV(U²+A₀UV+B²V²) 偶且非零，故 8P 满足判据。

因此 P 有无限阶。若 n>0 且 n(−3P)=0，则 3nP=0，矛盾。证毕。
## 为什么换符号和换原点也成立

除常规图外，置 V′=2r−2a−bz，W′=2s−2a−cz，则 V·V′=3b²z²、W·W′=3c²z²（V,W 也齐次化）。在相应的无穷点，改用 3b²z²/V′ 或 3c²z²/W′，即可消去形式分母。用四个符号 ++,+−,−+,−− 依次记无穷点。映像为 O、(−3c²,−3c²(b−c))、(−3b²,3b²(b−c))、(0,0)。只要 b,c 正且互异，两个因子 X+3b²、X+3c² 不会同时为零。即使某分母为零，也可用另一个式子先恢复非零的 V 或 W，再用 VW=X 恢复余者；缺失点恰是四个无穷点的像。

记 Z=(0,0)、Q=(−3bc,6bc(b−c))。切线给出 2Q=Z、2Z=O，Q 阶为 4。将上游正号 r,s 分别变号，用两圆锥交和弦线公式可得：

| 根号 r,s | 族点 F | 4F |
|---|---|---|
| +,+ | −3P | −12P |
| +,− | 2P+Q | 8P |
| −,+ | 2P−Q | 8P |
| −,− | −3P+Z | −12P |

四个无穷点和 a=0 的四点，其四倍均为 O 或 −4P。对 a=−(b+c)，两根相反时 Y=0；相同时用 r²=b²+bc+c² 得 X²−B²=−3(b+c)Y，且 Y≠0。所以二倍横坐标为 9(b+c)²/4，等于 2P+Z 的横坐标，四倍为 ±4P。故任取上述原点 p，4(F−p) 都是 P 的非零整倍。若正整数 n 消去 F−p，亦将消去该非零整倍，矛盾。

## 为什么同一对 b:c 能产生无限多种砖

以下不用椭圆曲线实群的拓扑理论。设 b,c 是互异正有理数。点 2P、4P、6P、… 的横坐标都是正数，且互不相同：倍点公式给出非负性；零会导致挠性；两个相同横坐标对应相等或互为负，亦与无限阶矛盾。

假设所有有理点横坐标都被某个正数 M 所界。对于上述正横坐标 x 和其非负纵坐标 y，利用倍点公式以及 B²x≤y²：
    
    B⁴ = (x²−B²)² + 2B²x² − x⁴ ≤ 4My² + 2My² = 6My².

对另一个正横坐标 u≠x 及非负纵坐标 v，取连接 (x,y)、(u,−v) 的弦，斜率平方至多为 3M+A₀。故

    B⁴ ≤ 6M(3M+A₀)·(x−u)²。

于是有固定的正间距，与有界区间可分成有限个更短小区间矛盾。Lean 直接按 ⌊Nx⌋ 分箱完成鸽巢论证。

现取任意目标 H≥0，再取有理点 X>(4H+3b)(4H+3c)，纵坐标取非负。由乘积公式得 V,W>0，反解为 a,r,s。若 a≤H，V(V−4a−2b)=3b² 强制 V≤4H+3b，W 同理，矛盾。所以正有理 a 无上界。若 b,c 已是正整数 Eisenstein 对，第三面也为平方，给 a,r,s 同清分母即得到整数砖；x/t=a 无界，因此共有无穷多种。此论证没有要求、也没有证明体对角线是整数。
