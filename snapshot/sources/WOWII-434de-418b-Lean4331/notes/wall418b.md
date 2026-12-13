# WOWII 418b：独立形式化与加强

[原题](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/WrittenOnTheWallII/GraphConjecture418b.lean) 对连通 n>3 的图，A 为最小度顶点集，e 为开邻域 N(A) 的诱导边数，p 为覆盖全部顶点所需的最少顶点不交路径数，断言 i(G)≤α(G−A)+ep。

**实际证明。** 任意有限非空简单图，任给 A，只要 A 的每个顶点有邻居，就有

> i(G) ≤ α(G−A)+min(ep,e+p−1)。

不需要连通。N(A) 的定义是至少与 A 的某个点相邻，可与 A 相交。

在 B=N(A)∖A 中选一个极大独立集，再扩成全图的极大独立集 D。令 W=D∩A，S=N(W)。显然 D 支配全图，|D∖A|≤α(G−A)，且 S 与 D 不交。

给每个 x∈S 选一个邻居 y∈D∩N(A)：若 x∈A，取与它相邻的 w∈W；否则 x∈B，用最初在 B 内选的极大独立集支配 x。边 xy 的两个端点分别在 S 和 D，所以不同 x 对应不同的边，得到 |S|≤e。若 e=0，因 A 的点均有邻居，故 W 为空。

若 D⊆A，则 B 为空，否则最初在 B 中选的极大独立集非空。此时 N(A)⊆A，W 的每个点与其任选邻居都是 N(A) 中的点，再次配对不同的边得 |W|≤e。因 p≥1，这同时给出两个界。

否则选 z∈D∖A。它既不属于 W，也不属于 S。在每条覆盖路径上，相邻的两个 W 标记之间必须有 S 标记，所以 W 标记数至多是 S 标记数加 1。若取到等号，路径必严格交替且两端为 W，不能含 z。因此包含 z 的那一条可节省 1。求和得 |W|≤|S|+p−1≤e+p−1。当 e,p≥1 时，(e−1)(p−1)≥0，又得 |W|≤ep。

Lean 主定理 PathExcess.arbitrary_set 与上游原题均已通过。额外独立 Python 回归 python3 checks/check418b.py 6：全部 1 至 6 点的 33,867 个有标号图，合计 1,943,810 对允许的 (G,A)，无反例。原题范围内 n=4 至 6 的 27,470 个有标号连通图中，有 480 个新界严格优于原式，不代表这些例子新界均非平凡或最优。

**先例。** 2026-07-23 的 [Codex Worklog](https://gist.github.com/siddhantdubey/22f22a7a23db5174ee59e32eaa8724aa) 在 “WOWII 418b” 段已声称证明原题及连通图的任意 A 版本。其摘要使用顶点覆盖加分类，分别处理 e=1 与 p=1；未在该条给出可取用的 Lean 证明，也未在摘要写出以上统一加法界或去掉连通性的版本。此次独立构造在发现上述摘要前已通过 Lean；不能称为原题的首个解答或首个形式化。
