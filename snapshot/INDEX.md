# 七份证明包 · 复验索引

在总包根目录先运行 `python3 check.py`，再运行 `python3 check.py --extract sources`。后者只写入尚不存在的 sources 目录。摘要核对用于检查传输完整性，不替代数学核验或独立数字签名。也可以用系统解压工具单独展开 packages/ 中的任一 ZIP。

## 依赖版本

在各自准备好的 Git 工作区中使用以下固定提交。下列变量均代表绝对路径。依赖不是本包的一部分，首次获取、缓存或编译需要网络，建议分版本使用独立目录并预留数十 GB。使用 Lean 官方工具链，Git、Bash 与不带 -O 的 Python 3.10+。先根据相应子包 README 获取 mathlib 缓存；两个 Lean 版本不要交叉使用 LEAN_PATH。

- ML436：[mathlib4 4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) · `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- MAT：[Matveev](https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550) · `4ecdc9f1dc6bac40a7f61ca41f620b176704e550`
- ML433：[mathlib4 4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) · `0df444a360eaa60ab8c11dca51a86af692955474`
- FC：[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9bc65daced6ad17f08f3fada894af359ce75c38b) · `9bc65daced6ad17f08f3fada894af359ce75c38b`
- YACHI：[Lean Playground](https://github.com/yachi/lean-playground/tree/fa9f1abf44db835b54667120a3c545a7eb2c30e7) · `fa9f1abf44db835b54667120a3c545a7eb2c30e7`

以下命令从总包根目录执行。先按上面说明为变量赋值，切换到每项对应工具链，再运行该项命令。FRESH=1 表示普通编译、模块重放之外，还对相应入口从空环境核验依赖。E 需在同一子包内依次进行主证明、题面对照与原仓桥接；可选的独立导出检查器另见该包 README。各项先例、未解决部分与正式命题的关系见 REPORT.md。

## 1. E · Lean 4.36.0

- 文件：`EulerBrick-Conjecture-E-Lean436.zip`，332,122 字节
- SHA-256：`ac97564eb7e1fb005f55c38949e7fc7c737db9af9c54e81d319da47de4e8c090`
- 入口：`PerfectCuboid.BrickPrimePower.conjecture_E`
- 核验：23 模块 + 原仓直连；两种入口从空环境重放；同一导出通过五个校验入口和正反对照。主日志：`evidence/rebuild.log`。

```bash
(cd "sources/EulerBrick-Conjecture-E-Lean436" && FRESH=1 bash verify.sh "$ML436" "$MAT")
(cd "sources/EulerBrick-Conjecture-E-Lean436" && python3 inspect.py upstream "$FC" "$YACHI")
(cd "sources/EulerBrick-Conjecture-E-Lean436" && FRESH=1 bash direct.sh "$ML436" "$YACHI")
```

## 2. #392f · Lean 4.33.1

- 文件：`WOWII-392f-31-Lean433.zip`，24,268 字节
- SHA-256：`9c3bb93835ec1c703fc5ee5656e110ffb386e409ea4419c52c53ac826ea525e1`
- 入口：`Root392.not_conjecture392f`
- 核验：两种入口分别核对 11 项；Graph392 全依赖重放。主日志：`logs/verify.log`。

```bash
(cd "sources/WOWII-392f-31-Lean433" && FRESH=1 bash verify.sh "$FC")
```

## 3. #402 · Lean 4.33.1

- 文件：`WOWII-402-Global-Lean433.zip`，164,292 字节
- SHA-256：`ab0995c14afff7ad05aba396f0c5ea17443d8c33fe8b2a57fd7e1a057150b763`
- 入口：`Global402.exact_maximum`
- 核验：第 4 版，34 模块、191 项；另有 4 个全依赖重放入口。主日志：`logs/rebuild.log`。

```bash
(cd "sources/WOWII-402-Global-Lean433" && FRESH=1 bash verify.sh "$FC")
```

## 4. #13 · Lean 4.33.1

- 文件：`Eisenstein-Order-Lean433.zip`，37,920 字节
- SHA-256：`8bd7be1d4c0f62f14f62d67c2ad6fbc8a13f556f32d850e455c8edeaf47f2b35`
- 入口：`Eis.Upstream.exact_projective_order`
- 核验：主证明 86 项、原仓桥接 9 项；Eisenstein 全依赖重放。主日志：`logs/rebuild.log`。

```bash
(cd "sources/Eisenstein-Order-Lean433" && FRESH=1 bash verify.sh "$ML433" "$YACHI")
```

## 5. #15 末问 · Lean 4.33.1

- 文件：`TwoRoot-Fresh-Lean433.zip`，32,967 字节
- SHA-256：`3536644328659c2746ba24e08b9c360a4c73991353d68fda7e15afb1348be696`
- 入口：`PerfectCuboid.split_two_iff_char_two`
- 核验：6 模块两次干净构建、38 项；Answers 全依赖重放。主日志：`logs/first.log`。

```bash
(cd "sources/TwoRoot-Fresh-Lean433" && FRESH=1 bash verify.sh "$ML433" "$YACHI")
```

## 6. 边长必要条件 · Lean 4.33.1

- 文件：`Cuboid-ThreeFifths-14396-Lean433.zip`，137,803 字节
- SHA-256：`163bab0014d15433264388590207a87f580e9d1fba14ff04e7297fd30f26f85f`
- 入口：`EulerBrick.IsPerfectCuboid.power_three_fifths / precise_prime / cofactor_seven_thirteenths / no_early_exception`
- 核验：43 模块、141 项；ConcreteBrick 全依赖重放，Support 与 Early 单独重放。主日志：`logs/finalV7Clean.log`。

```bash
(cd "sources/Cuboid-ThreeFifths-14396-Lean433" && FRESH=1 bash verify.sh "$ML433" "$FC")
```

## 7. #418b / #434d / #434e · Lean 4.33.1

- 文件：`WOWII-434de-418b-Lean4331.zip`，46,643 字节
- SHA-256：`d53090675916300440635a2bcb31e2c0d10abaa573e501fd224106a1ec927cba`
- 入口：`PathExcess.arbitrary_set / PackingBound.arbitrary_set / CenterBound.main`
- 核验：两个入口各 9 项；Proofs 全依赖重放。主日志：`logs/replay433.log`。

```bash
(cd "sources/WOWII-434de-418b-Lean4331" && FRESH=1 bash verify.sh "$FC")
```
