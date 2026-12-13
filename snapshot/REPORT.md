# 欧拉砖、图论反例与极值｜Lean 研究报告

**总验收 · 2026-12-13 00:30:31 UTC**　研究窗口：2026-12-12 16:41:27 至 2026-12-13 00:41:27 UTC。此版仅记截至封存时已核验的成果。

最值得先看的两项：对欧拉砖，证明了一条适用于所有棱长的数论结论；对一条图论猜想，找到了可用纸笔复核的 31 点反例。另一个已有反例的问题，则推进到精确极值。整数完美长方体是否存在，仍未解决。

## 1. 欧拉砖的任一条棱，都有至少两个不同素因子

**Conjecture E · 全称证明**

只要长方体的三条棱和三条面对角线都是正整数，它就是欧拉砖。**不要求体对角线是整数，也不要求三棱互素。** 任取一条棱 u、质数 p、整数 k≥0，本次证明了：

> u ≠ pᵏ，且 u ≠ 2pᵏ。

所以偶棱除以 2 后也至少有两个不同素因子。两个例子说明下界“两个”没有再提高的空间：欧拉砖 (44,117,240) 有 44/2=2×11，欧拉砖 (85,132,720) 有 85=5×17。第一块砖还有面对角线 125=5³，因此不能把结论中的“棱”换成“面对角线”。

### 为什么这不是有限验证

从假定的一条素数幂棱出发，把两个直角三角形各作平方差分解。沿广义佩尔方程递降，把问题归到奇数 x=pᵐ 和指数比 v 上，其中 4 整除 v。这里 x 不是棱长，也不一定是素数。

- 3≤x≤1331：对 665 个奇数各找到一个周期证书，由 Lean 内核逐一核验。每份证书排除该 x 的**所有**可能指数比，不是给指数设上限。
- x≥1333：递推式按模 x⁸ 展开，得到 x⁸<226800v；已形式化的 Matveev 对数下界同时推出 2v<10¹⁵(log x)²(1+log(2v))。这两项从 1333 起互不相容，覆盖所有剩余 x。

### 对应哪一道题

[yachi 的清单第 7 项](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/README.md#what-is-still-open) 在固定版本仍列此问为开放问题。[原 Lean 文件](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/BrickPrimePower.lean) 给出了等价的整数方程，没有把最后的不可解性证明完。本包既独立证明所需归约，也直接导入原作者未经修改的归约文件完成闭合。核心定理是 `PerfectCuboid.BrickPrimePower.conjecture_E`，三条棱的统一版本是 `EulerBrick.IsEulerBrick.no_prime_power`。

此前对完美长方体的边做出的排除，要求额外的体对角线为整数，不能倒推这里的欧拉砖定理。完整的中文手证在首包 `paper/EulerBrick-E.pdf`；[Matveev 形式化](https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550) 由固定的源文件构建，未把它增列为公理。

复验包：`EulerBrick-Conjecture-E-Lean436.zip`，Lean 4.36.0。

## 2. 31 个点就能推翻一个支配数不等式

**WOWII #392f · 原题反例**

把集合外每个点都至少有两个邻居在集合内的最小集合大小记为 γ₂。μ 表示最大匹配大小。令 A 是最小度点集，A₂ 是度数恰为 2 的点集；N 是开邻域，X 是恰有一个邻居落在 N(A) 的点集。[原题](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/WrittenOnTheWallII/GraphConjecture392f.lean) 猜想，每个超过两点的连通简单图都满足：

> γ₂(G) ≤ μ(G) + μ(G[N(A₂)]) + |X|。

**取 3 份同样的九点块，添两个枢纽 p、q，各接一片叶子。每份只从 0 号点连到两个枢纽，不加其他边。** 这给出 31 点、44 边的连通图，左边是 17，右边只有 14+0+2=16。

九点块的 12 条边为 `04 05 15 16 18 26 27 28 36 37 38 47`。即使豁免 0 号点的支配要求，其他八点仍迫使块内至少选 5 点。这个局部断言只需核验 512 个子集；其余部分对任意块数 k 证明。首个反例取 k=3，而不是枚举 31 点图的全部子集。

- 每块选 0、1、2、3、4，再选两片叶子，恰好二支配。两叶必选，所以 γ₂=5k+2。
- 每块可取不相交的 04、15、27、36，再加两条挂叶边。匹配中至多两条边接触枢纽，其余每块至多四条，故 μ=4k+2。
- 度 2 的是各块的 4、5，它们的邻域由各块的 0、1、7 组成，其中无边。最小度为 1；恰有一个枢纽邻居的只有两片叶子，所以 |X|=2。

> 左边 − 右边 = k−2。每个 k≥3 都是反例，且偏差可以任意大。

`Root392.parameters` 给出 k≥2 的精确参数，`Root392.exact_gap`、`Root392.thirty_one` 和 `Root392.not_conjecture392f` 给出差值、具体反例和原命题的否定。公开 [PR #10255](https://github.com/google-deepmind/formal-conjectures/pull/10255) 处理的是**最小度至少 2** 的情形，甚至不要求连通。该正面结果已于 2026-12-12 00:45:24 UTC 登记为 PALOMAR-2026-12-12-000003，固定版本 `11e634d042aa03171188bda9cddbcff3fe73e3db`。我们的图最小度是 1，故两者并不矛盾。没有证明 31 是最小点数。

复验包：`WOWII-392f-31-Lean433.zip`，Lean 4.33.1。

## 3. 已知不等式会失败，最坏能差多少？

**WOWII #402 · 从反例到精确极值**

令 I 是最小度层诱导子图中的孤立点数，X 是恰有一个最大度邻居的点数，γₜ 是全支配数，即集合内外每个点都必须有集合内的邻居。对 n 点连通简单图定义 t=γ₂−2(I+X+γₜ)。[原题](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/WrittenOnTheWallII/GraphConjecture402.lean) 猜想 t≤0。

**原题反例已有先例。** [AI Village 的 §7ba](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/8bd9f691fd56a2ba070ba3a2cb3b6c8750ad6d71/README.md#L7971) 已公开 11 点、21 边的例子和 t 无界的图族。这里另有 11 点、20 边例，γ₂=5、γₜ=2、I=X=0。不能把反驳原题或证明偏差无界当作本次首创。继续推进的是：把所有同阶图放在一起，求精确最大值，并构造达到上界的图。

> 每个 n≥29，最大 t = ⌊(n−12)/2⌋。若要求有叶子，同一公式从 n≥13 起就成立。

例如 n=100 时，最大偏差是 44。上界从一个补集论证开始：先把最小全支配集和计入 I 的点合为 F，再取包含它的最小二支配集 S，证明 F∪(V∖S) 同样二支配。这样得到粗界 2γ₂≤n+|F|。要达到精确常数项，还需处理最大度层、临界等号和可交换的顶点。本包第四版给出全部情况及每一阶的构造。

### 如果禁止叶子

当 n≥50,000，且最小度至少 2，令 q=⌊√(20n)⌋，a=⌊(q+5)/10⌋。则最大 t 恰为：

- n+5a²≤aq+7 时，取 ⌊(2n−q−3)/4⌋；
- 其余情形，取 ⌊(2n−q−4)/4⌋。

这里的 7 不能一律改成 6。取 n=50,307，q=1003、a=100，恰好落在临界值 7；最大偏差是 24,902，改成 6 就少算了 1。无叶子的代价由此量化为约 √(5n)/2，而不是常数。

`Global402.exact_maximum`、`Global402.exact_with_leaves`、`Fine402.exact_maximum` 分别对应三个范围。均同时证明上界和存在达到例。没有断言门槛 29 或 50,000 最小，也没有分类所有极值图。

复验包：`WOWII-402-Global-Lean433.zip`，Lean 4.33.1。

## 4. 一个 Eisenstein 族点在每个指定特化上都有无限阶

**yachi #13 · 形式化原文旁的文字问题**

[原文件](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/LatticeBox.lean#L257) 证明了一个族恒等式：r²=a²+ab+b²，s²=a²+ac+c²；[第 13 项](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/README.md#L732) 另问这个族点是否具有无限阶。原仓没有写好一个等待填空的无限阶 Lean 定理，所以需要先给出精确的点、群律和原点。

取 [a:r:s:z]=[1:1:1:0] 为原点，转到模型 Y²=X(X²+(4b²−2bc+4c²)X+9b²c²)。置 P=(bc,2bc(b+c))。给定的正根族点对应 −3P；坐标相等本身不等于无限阶证明。另证：

> 在 ℚ(b,c) 上，以及每一对互异的正有理数 b,c 上，对任意整数 n≥1，都有 n·F≠0。

这里 F 为该族点。证明给出原射影点到 Mathlib 椭圆曲线群的双射，并按该双射传递群律；不是另行证明概形同构。四种根号符号都成立，原点也可选在无穷远、a=0 或 a=−(b+c) 上的任一点。原仓自然数公式的直接桥接按 0<c<b 处理其自然数减法。

`Eis.Generic.projective_order`、`Eis.rational_projective_order` 分别证明函数域和有理特化版本；`Eis.Upstream.exact_projective_order` 调用原始 `family_identity`，在原点群上证明相应结论。进一步，正整数 b≠c 且 b²+bc+c² 为平方时，`Eis.Upstream.infinitely_many_shapes` 得到固定 b:c 下无限多种不成比例的整数 Eisenstein 砖，例如 5:3。**不是 A₃ 完美盒的存在性证明。**

复验包：`Eisenstein-Order-Lean433.zip`，Lean 4.33.1。

## 5. 先区分「两个根」的含义，再回答正特征问题

**yachi #15 末问 · 两根边的边界**

考虑域 K 上三个非零多项式 a,b,c，要求三组两平方和与三平方和都是非零平方，且 a,b,c 不全是同一多项式的常数倍。[原仓](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/PolyTwoRootGeneral.lean) 已处理特征零的两根情形，[第 15 项的末问](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/README.md#L734) 指向正特征。结论取决于怎样数根：

- **完全分裂，只有两个不同一次因子。** 存在有这种棱的例子，当且仅当 K 的特征为 2。正例是 (X(X−1),1,X)。
- **只数基域看得到的根。** 奇特征也可能恰有两个。𝔽₅ 上的 X⁶−1 只在 ±1 为零，但未完全分裂；本包对上游给出的完整例子检验了这一区别。
- **数代数闭包中的不同射影根。** 特征不是 2 时，把三棱和体对角线都齐次化到三棱的最高次数 D，每一项都有至少四个不同射影根。次数不足 D 时才计入无穷远点。这四项不含面对角线。

证明把三个平方差分解整理成至多七项的中心对称支撑。在 0、1、∞ 处对比最低和最高两项，迫使六边形三条边长在系数域中同时为零；正特征 p 时再利用 X↦Xᵖ 的单射性递降。不需假设系数域完美。

`PerfectCuboid.split_two_iff_char_two`、`PerfectCuboid.rational_two_five`、`Projective.geometric_four` 分别覆盖三个含义。上游十份文件按哈希核对，三个依赖文件仅在临时副本做版本兼容调整，原核心题面不改。特征零另有 [Sato 的预印本](https://hexagonmath.org/2612.00964v1) 声称更广分类，不代替奇特征证明。没有解决第 15 项其余存在性、族与一般复曲线问题。

复验包：`TwoRoot-Fresh-Lean433.zip`，Lean 4.33.1。

## 6. 完美长方体的每条棱都必须通过一道 3/5 次幂筛选

**Formal Conjectures · 必要条件**

[公开题面](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/Wikipedia/EulerBrick.lean) 的完美长方体比欧拉砖多要求体对角线为整数。现在另加本原条件：三棱最大公约数为 1。任选一棱 u，若为奇数令 N=u，若为偶数令 N=u/2。对任意素数幂 q=pᵏ 整除 N，且 k≥1，本轮最后得到：

> q¹⁰ ≤ 32 N⁶，即 q ≤ √2 · N^(3/5)。

这是对**整段素数幂**的限制，无需 k 是最高指数。[Yi Yu 的预印本](https://doi.org/10.5281/zenodo.24702719) 比较的是 N=pᵏm 且 p 不整除 m 时的 p≤m²。这里从 q³≤N²，到 q¹¹≤16N⁷，再到现在的 3/5 次幂。新一步保留两个本来要消去的整数误差，把同一素数幂拆成两段，再利用两段的整除关系。证明包中的主入口是 `EulerBrick.IsPerfectCuboid.power_three_fifths`；第 3A 节给出纸笔证明。

**两代筛选确实不同。** 欧拉砖 (5491,41580,46512) 的所有素数幂都通过前两条幂界，每个普通素因子都不超过对应 N 的平方根。但 5491=17²×19，取 q=289，289⁴>32×19⁶，所以新界能将它排除。这个例子经过 Lean 检验，另一个[已知三素因子定理](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/README.md#L463) 也能排除它。这里比较的是本包两代筛选，不是相对所有文献的新增排除。

另外可取 j=20i+19（i 为非负整数），N=3^(5j)·(3^(3j)+2)。这一族 N 都有 3、5、11 三个不同素因子，也都满足本包先前的两条幂界及 p²≤N，却仍会被 3/5 界排除。`EulerBrick.Comparison.beyond_two_primes` 证明的是整数筛选条件的差别，不是构造了相应欧拉砖。

### 素因子超过 √N 时，位置几乎被钉死

这里改写 N=pm。若 p>m，则不能只是落在 m 和 √2 m 之间，它必须恰是 **⌊√2 m⌋**。令 r=2m²−p²，还要同时有：

> m>512，　0<r<m，　512²r<m²，　r²⁷<2⁴⁰m²⁶。

关键是从勾股关系中提取三个分母 s<t<u。它们不仅满足 s²+t²=u²+1，最小公倍数还恰好是 m²，且 (s²−1)(t²−1)(u²+1) 必须为平方。把这个平方根与整数多项式比较，就能逼出上述限制。即使不要求 ⌊√2 m⌋ 是素数，只用 r>0 和最后一条，余因子计数 F(X)（0≤m≤X）也满足 F(X)²⁷≤2¹²¹X²⁶，即自然密度为零。**这说的是整数 m 的候选集，不是对长方体计数。**

在这个例外分支上，m 的每个素因子 b 还满足 b²≤m；每个正素数幂 B 整除 m 时，23B≤m、B²⁶≤4096m¹⁴。后一条的 7/13 次幂不能套用到任意原棱。入口见 `precise_prime`、`PowerBound.Rare.effective`、`cofactor_profile` 和 `cofactor_seven_thirteenths`。

**例外分支还过不了前 14,395 个余因子。** `EulerBrick.IsPerfectCuboid.no_early_exception` 给出 m≥14,396，进而 N≥293,088,164。证明没有调用外部素数表。假设 m 更小，由夹逼得 0≤x=985p+17−1393m<29；因 408·1393+1=985·577，有 m≡408(x+968) (mod 985)。m 除以 985 的商不到 15，内核只需核查 29×15 个格子，可将候选压到 15 个，再用上述余因子界逐个排除。**这两个下界都仅针对 p>m，不能当作所有棱的下界。**

独立脚本对 N=2 至 1,000,000 做了分层统计：q³ 界排除 452,608 个，单素数界和 q¹¹ 界合并再排除 256,968 个，例外分支限制再排除 26,260 个，3/5 界再排除 1,138 个。余下 263,025 个整数并不代表存在相应长方体。

复验包：`Cuboid-ThreeFifths-14396-Lean433.zip`，Lean 4.33.1。

## 7. 三个已有先例的图论命题

**WOWII #418b、#434d、#434e**

单看题库的 “research open” 会误判。下列三题在选定版本仍保留该元数据，但随后查到较早的公开解答或摘要。本包的价值是提供可重放的证明与部分加强。

- [#418b](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/WrittenOnTheWallII/GraphConjecture418b.lean)：i 为独立支配数。任意非空有限简单图，任取点集 A，只需 A 中每点有邻居。令 e 为开邻域 N(A) 诱导的边数，p 为覆盖全图的最少互不相交路径数，则 i≤α(G−A)+min(ep,e+p−1)。[7 月的工作记录](https://gist.github.com/siddhantdubey/22f22a7a23db5174ee59e32eaa8724aa) 已写明原题及连通图任意 A 的论证。
- [#434d](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/WrittenOnTheWallII/GraphConjecture434d.lean)：s 为补图的退化度。任取非空点集 B，只要其中各点均有邻居，则 i+c(G[N[B]])≤s+2，其中 c 是分量数。原题取 B 为离心率最大的顶点集。
- [#434e](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/WrittenOnTheWallII/GraphConjecture434e.lean)：连通且至少两点，令 C 为图的中心点集，则 i+maxᵥ min꜀∈C d(v,c)≤s+2。这里用的是“最远顶点到最近中心的距离”，不是任一中心点的离心率。[Zixuan He 11 月 30 日的预印本](https://doi.org/10.5281/zenodo.24670206) 已声称证明 #434d 和 #434e。

最后一包的 `AllDirect.lean` 保持原题签名，`Proofs.lean` 仅导入所需定义，避免引入原题占位证明。两种入口的公理审计和重放都通过。

复验包：`WOWII-434de-418b-Lean4331.zip`，Lean 4.33.1。

## 8. 如何判断证明和题目真的对应

**版本 · 核验 · 保留问题**

**第一步：检查题面。** 带有 Lean 证明的不一定是题库里已写好的同一个定理。#392f、#402 直接给出已形式化全称命题的否定；#418b、#434d、#434e 按原签名证明。E 是原 Lean 方程归约后的未决结论。#13、#15 是围绕已有 Lean 项目的文字扩展。完美长方体必要条件是自行提出的派生定理。

**第二步：检查证明。** 每项都有真实的 Lean 编译、关键定理的公理清单、模块重放和选定入口的全依赖重放。允许的公理只有 propext、Classical.choice、Quot.sound 或其子集；验收定理无 sorryAx、自造公理或原生判定信任项。有限枚举和脚本只作复核或提供内核会重新检查的证书。普通 leanchecker 与 Lean 共用内核。

**第三步：确认版本。** E 为兼容 Matveev 用 Lean 4.36.0，另外六包用 4.33.1。yachi 原项目锁定的是 4.35.0；未声称所有结果都在上游默认工具链运行。E 的同一份证明项导出经过五个检查入口的正、负对照和正式检查；有的共享代码，不能说是五套独立证明。

**第四步：区分查重和验算。** 本轮按题号、公式、题库提交和项目归约检索。已发现的先例已标出；未检到相同结论不代表不存在。Lean 不判断优先权、文字问法的唯一解释，或文章是否已通过同行评审。所有材料保留私有，未向上游、登记系统或期刊提交。

解压总包，先执行 `python3 check.py` 核对摘要；再用 `python3 check.py --extract sources` 安全展开七个独立包。脚本不联网，不自动执行证明文件。要实际重编 Lean，按 `INDEX.md` 和各包 README 准备对应工具链和依赖，再运行各自的 verify.sh。首次获取依赖需要网络、时间和额外磁盘空间。
