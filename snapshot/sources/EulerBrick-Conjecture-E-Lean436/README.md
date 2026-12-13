# 欧拉砖的棱不可能是素数幂 | Conjecture E

**结论**：对任一欧拉砖的任一条棱 u，任何素数 p、任何 k≥0，均有 u ≠ p^k 且 u ≠ 2p^k。等价地，u 本身及其为偶数时的 u/2 都至少有两个不同素因子；两种界都有实例达到。欧拉砖只要求三条棱和三条面对角线为正整数，空间对角线任意。

**范围**：证明给出 yachi 在 2026-12-12 公开 Lean 项目中仍列为 open 的 Conjecture E 的肯定答案。该项目已将问题等价化为一个整数方程并给出指数间距。这里解决的是剩余的全称命题，不是完美长方体存在性。已知只排除完美长方体某些边长的结果不能直接推出这里的欧拉砖结论。不据此主张全球首证、论文同行评审或上游采纳。

## 入口

- 先读 `paper/EulerBrick-E.pdf` 或离线 `paper/EulerBrick-E.html`，7 部分中文证明；`paper/proof-zh.md` 为排版源。
- 核心 `proof/ConjectureE.lean`：`PerfectCuboid.BrickPrimePower.conjecture_E`、`no_equation` 逐项对应[原始等价归约](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/BrickPrimePower.lean)的两边取否定，`EulerBrick.IsEulerBrick.no_prime_power` 覆盖三条棱。原项目的[开放问题清单第 7 项](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/README.md#what-is-still-open)。
- 加强 `proof/Sharp.lean`：`IsEulerBrick.no_twice`、`IsEulerBrick.two_prime_factors`、`sharp_odd`、`sharp_even`。例如 85=5×17、44/2=2×11。不能把“棱”改成“面对角线”：一个例子的面对角线为 125。
- 两条对照路径。① 使用与原文相同的定义，重新推导所需的归约，不依赖原项目的证明；`inspect.py upstream` 核对原始源码与定理签名。② `direct.sh` 另建临时副本，仅撤去两处重复的定义、换成导入原项目，并以 `DirectOriginal.lean` 直接应用其原始等价定理的正向蕴含。三份原文件均以 SHA-256 校验，未经修改。原项目锁定 Lean 4.35.0；为兼容 Matveev，本次两路都在 4.36.0 运行，未宣称在 4.35.0 上验证。
- 证明不调用 Python 或外部数值计算。对奇数 x≤1331 的 665 条证书在 `proof/Cover.lean` 由 `decide +kernel` 检查，不依赖可信原生算术、浮点四舍五入或新公理。这里 x 是从两组平方差中分离的素数幂，不是所假设的那条棱。大 x 由佩尔递降、四阶提升与已形式化的显式对数下界排除。
- 精确声明与核验输出见 `evidence/`。两组主定理和强化定理只依赖 `propext`、`Classical.choice`、`Quot.sound`。标准内核重放与其他检查器都检查证明项，不负责判断文字解释、上游问题翻译或优先权。

## 重现

须有 Git、Python 3.10+（勿启用 `-O`）、Bash 和 Lean 4.36.0 官方发行版。以下从解压后的本目录执行。首次下载构建依赖需联网和数 GB 空间；较小机器可用 `JOBS=1`。请在路径不含冒号的新目录中操作，首次重现不要带入旧 `out/`。不用执行任何部署或提交。

```bash
sha256sum -c SHA256SUMS                 # macOS: shasum -a 256 -c SHA256SUMS
python3 replay_certificates.py          # 可选：独立的 2×2 矩阵核算，916 个剩余类
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export PATH="$(lean --print-prefix)/bin:$PATH"
B="$PWD"
D="$(mktemp -d)"
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4 "$D/mathlib4"
git clone https://github.com/jcobosmeta/lean-matveev-theorem "$D/matveev"
git -C "$D/matveev" checkout 4ecdc9f1dc6bac40a7f61ca41f620b176704e550
(cd "$D/mathlib4" && lake exe cache get $(cat "$B/pins/imports.txt"))
FRESH=1 JOBS=3 bash verify.sh "$D/mathlib4" "$D/matveev"
```

`verify.sh` 核对 mathlib 提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842、各传递依赖与 Matveev 的 252 个源仓库文件；原样构建所需的 159 个 Matveev 模块。本包 23 个 Lean 模块均以警告为错误、禁用自动隐含参数编译。随后逐项核对公理列表，重放 ConjectureE 与 Sharp。设定 `FRESH=1` 可从空环境重放 Sharp 及传递依赖，时间长于普通重放。完整日志见 `evidence/rebuild.log`。复现记录默认保留在 `out/`。

```bash
git clone https://github.com/yachi/lean-playground "$D/yachi"
git -C "$D/yachi" checkout fa9f1abf44db835b54667120a3c545a7eb2c30e7
git clone --no-checkout https://github.com/google-deepmind/formal-conjectures "$D/fc"
git -C "$D/fc" checkout 9bc65daced6ad17f08f3fada894af359ce75c38b
python3 inspect.py upstream "$D/fc" "$D/yachi"
FRESH=1 bash direct.sh "$D/mathlib4" "$D/yachi"
```

上游签名核对见 `evidence/statements.log`；直接导入的结果见 `evidence/direct.log`。对 [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/Wikipedia/EulerBrick.lean) 的 ℕ+ 定义仅作逐字定义比对，不导入该项目的开放占位命题。

## 可选：导出证明项，再用其他内核核查

```bash
bash independent.sh "$D/mathlib4"                 # 顺序校验全部五个入口
# 或只选择一部分：
bash independent.sh "$D/mathlib4" nanoda con-leche
```

每次生成一份约 847 MB 的新导出。需在 PATH 中有 Lean 4.36.0 附带的 leanexport 和相应检查器。校验先用两个正确的自然数等式，再故意把 3=3 的证明替换成 2=2 的证明，要求每个入口一收一拒。因此日志中 **wrong 的非零退出、类型错误或 panic 专用于负对照，属预期**；full 行才是对本证明的校验。不要设置 CALIBRATE_ONLY。五个入口是 nanoda、con-leche --verified、leanchecker-paranoid、leanchecker 和 lean4lean；有的共享代码，并非五份独立数学证明。

`evidence/independent.log` 记录了导出中 8 个根定理、3 个标准公理和校验退出状态。导出 15,751,034 行、846,535,280 字节，SHA-256 为 `d471b6fef2d45bda971cb3379dddd6ccc99dc952222b549e42e1fbb310fc3e95`。从干净重编的第二份对象再导出，实测得到相同 SHA-256（`evidence/reexport.sha256`）。全部五个入口均通过了正反对照并接受正式导出。各入口对内建对象或声明组的计数口径有别，不以总数作为验收条件。仅存日志和生成脚本，不附带可执行程序或巨大二进制缓存。`evidence/binaries-linux-x86_64.log` 记录本次发行程序的摘要，其他平台可不同。附在 evidence 中的探索与生成脚本只解释证书从何而来；`cp` 到临时目录后执行 `python3 gen.py 665` 可从两份 dat 文件重建 Cover.lean，无需运行搜索。

## 引用和归属

- yachi, Lean Playground, PerfectCuboid/BrickPrimePower；原始定义与方程归约归其原作者。上游文件单独获取，不附带其原仓库。
- Copyright 2025 The Formal Conjectures Authors，[EulerBrick](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/Wikipedia/EulerBrick.lean)。ℕ+ 定义按原文保留；本包增加了证明。Apache 2.0 许可文本见 `pins/LICENSE`。
- E. M. Matveev (2000), [An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II](https://doi.org/10.1070/IM2000v064n06ABEH000314), Izvestiya: Mathematics 64, 1217–1269。Javier Cobos del Álamo 与贡献者，[Matveev's theorem in Lean 4，实数版](https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Statement.lean#L75-L85)。从锁定的源码构建，没有把该定理当作额外假设。数学库依赖分别按原项目许可提供。
