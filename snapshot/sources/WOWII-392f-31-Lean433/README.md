# WOWII #392f：一个反例族（31 点及精确公式 Lean 验证版）

## 结论

原题的全称版本不成立。取 3 个下面的块，31 个顶点，2-支配数恰为 17，而右边恰为 14+0+2=16。对每个 k≥2，左边减去右边都恰为 k−2，反例偏差可以任意大。计算这些参数完全不需要枚举整张图的支配集或匹配。

- 固定题面：[Formal Conjectures 9bc65dac](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/WrittenOnTheWallII/GraphConjecture392f.lean)。
- 上游 [PR 10255](https://github.com/google-deepmind/formal-conjectures/pull/10255) 与 [Palomar 记录](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000003) 截至 2026-12-12 的公开进展只证明最小度至少 2。此处最小度是 1，因而不与上述正面结果冲突。公开检索并非优先权认证，本地验证也不等于已被题库或期刊接收。
- 关键是原题区分两个集合：A 是最小度顶点集，A₂ 是恰好度 2 的顶点集。若把 X 中的 A 也替换成 A₂，本例不再是这个命题的反例。

## 手工检查

九点块的顶点编号 0 至 8，边为 04、05、15、16、18、26、27、28、36、37、38、47。只有 0 会连到块外。即使完全不要求 0 被支配，满足其余八个顶点 2-支配条件的集合 D 仍至少要取五点。

证明：记 a=|D∩{2,3}|，b=|D∩{6,8}|。若 a<2，未入选的 2 或 3 只能从 {6,7,8} 获得两个邻点，故 b≥1；若 b<2，同理有 a≥1。所以 a+b≥2。

1. 若 0 入选，{4,7} 与 {5,1} 各至少选一个，否则 4 或 5 这个度 2 的点无法被支配。总数至少 1+1+1+2=5。
2. 若 0 未入选，4、5 均须入选。除非 a+b=2 且 1、7 都未入选，否则已有五点。该例外中，若 a=b=1，则未入选的 2 或 3 只有一个已选邻点；若 a=2、b=0 则 1 只有 5 已选；若 a=0、b=2，7 只有 4 已选。均矛盾。

把 k≥3 个这样的块分别通过 0 连到两个公共枢纽 p、q，每个枢纽再接一个各自的叶子。不增添其他边。图连通，共 9k+4 点、14k+2 边。

- 两叶必选；每个块至少取五点。反过来，两叶及每块 0、1、2、3、4 构成 2-支配集，因此 γ₂=5k+2。
- 匹配中至多两条边接触枢纽，余下的每个九点块至多贡献四条。两条挂叶边及每块 04、15、27、36 正好达到 μ=4k+2。
- 度为 2 的顶点恰为每块中的 4、5；其邻域是每块中的 0、1、7，所诱导子图无边，匹配数为 0。
- 最小度为 1，最小度点集恰是两叶，其邻域为 {p,q}。只有两叶恰好各接触一个枢纽，每个 0 都接触两个，其他顶点接触零个。因此 |X|=2。
- 差值为 k−2；k=3 的手算版本是 31 点、17>14+0+2。这里没有声称 31 为最小反例。

## 形式化覆盖范围

本版 Lean 直接证明：对每个 k≥2，四个参数精确等于 5k+2、4k+2、0、2；对每个 k≥3，该构造反驳原不等式，进而否定原全称命题。Root392.parameters 是参数公式，Root392.exact_gap 是精确差值，Root392.thirty_one 是 31 点例子，Root392.not_conjecture392f 是原命题的否定。

Graph392.lean 直接导入上游 Domination、Matching；Direct392.lean 采用上游原始全集导入 FormalConjecturesUtil。两个文件共享完全一致的证明体。Root392.not_conjecture392f 把上游任意宇宙命题在 Type 0 上实例化，对闭合的全称命题取否定。反例顶点类型完全位于 Type 0，因此足以推翻原断言。不是导入带占位证明的题面再推导矛盾。

Root392.local_five 的 decide +kernel 只在九点块使用 Lean 内核穷举 512 个子集；类比十亿量级的整图枚举并未发生。其余构图、连通性、度数、X、诱导图、支配上下界、匹配上下界及主反例是一般参数证明。未调用原生外部判定。核心定理通过 #print axioms 审查，仅依赖 propext、Classical.choice、Quot.sound。

## 复验

环境：Lean v4.33.1，mathlib 0df444a360eaa60ab8c11dca51a86af692955474，formal-conjectures 9bc65daced6ad17f08f3fada894af359ce75c38b。克隆相应上游并按其 README 配好 elan、mathlib 缓存和依赖后，在本目录执行：

    bash verify.sh /absolute/path/to/formal-conjectures
    FRESH=1 bash verify.sh /absolute/path/to/formal-conjectures

第二行可选，在普通模块复放之外再从空环境回放 Graph392 及依赖。inspect.py 校验上游文件哈希、机械构造否定后的文本与 Lean 题面是否相同，另以独立 Python 枚举复核。不需要把该程序的输出作为 Lean 的前提。日志位于 logs/。本地研究材料，未经对外提交。

