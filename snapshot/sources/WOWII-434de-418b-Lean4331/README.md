# WOWII 434d、434e 和 418b · 原题版本直接复核

**结论**：三个公开 Lean 命题均已通过 Lean 4.33.1 检验。它们在选定的 formal-conjectures 版本仍标为 research open，但均已发现更早的非形式化证明或证明摘要。这里交付独立推导与机器证明，不把它们列为全球首次解决的问题。

先读 notes/wall434.md 和 notes/wall418b.md。前者比较 Zixuan He 于 2026-11-30 的 [两题论文](https://doi.org/10.5281/zenodo.24670206)，后者列出 2026-07-23 出现的 [418b 证明摘要](https://gist.github.com/siddhantdubey/22f22a7a23db5174ee59e32eaa8724aa)。

## 两种核验方式

- AllDirect.lean：导入上游 FormalConjecturesUtil，含这三题的原始文档、命名空间、变量、元数据和定理签名；将各题中原本待证部分替换为证明。在本路径中没有修改形式化定义或原题量词。属性 research open 是题库的历史元数据，不是对今日解决状态的判定。
- Proofs.lean：同一证明的轻量独立入口，直接导入原仓库中需要的数学定义模块，不导入题库的占位结论。两份入口声明了相同名字，分别编译，不应互相导入。
- logs/replay433.log 是实际复核日志。三个原题、六个加强或辅助结论的 #print axioms 均只有 propext、Classical.choice、Quot.sound。两个入口均用 -DwarningAsError=true 和关闭自动隐式变量的配置编译，并使用官方 leanchecker 重新核验新声明。另对轻量入口执行 leanchecker --fresh，从空环境重放该模块连同导入声明。leanchecker 重用 Lean 内核，不是独立于 Lean 的第三方验证器。
- 两个独立有限枚举脚本和输出附于 checks、logs；它们只作核对，不是全称证明。

## 重建

固定 formal-conjectures：9bc65daced6ad17f08f3fada894af359ce75c38b；Lean 4.33.1，编译器 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6；mathlib4 0df444a360eaa60ab8c11dca51a86af692955474。验证环境为 Linux x86_64，官方 Lean 压缩包的 SHA256 已校验。请先准备 Lean/elan、Git、Python 3 及足够的依赖与缓存空间。

在本文件所在目录执行，建议把上游仓库放在另一个目录：

    git clone https://github.com/google-deepmind/formal-conjectures.git ../formal-conjectures
    git -C ../formal-conjectures checkout --detach 9bc65daced6ad17f08f3fada894af359ce75c38b
    (cd ../formal-conjectures && lake exe cache get)
    FRESH=1 ./verify.sh "$(cd ../formal-conjectures && pwd)"

其中首次构建需要联网准备依赖，大约需要十几 GB 磁盘空间。已有相同版本依赖的目录可直接传入。去掉 FRESH=1 只跳过耗时较久的全依赖重放，不跳过原题编译、声明核验、公理检查和模块重放。脚本将本次输出放入 out/，不覆盖 logs/ 中交付前的原始复核记录。

inspect.py 依据 upstream.json 复查 15 个原始关键文件的 Git blob，并比较三个题目的声明原文。上游项目的 Apache 2.0 许可证一并保留。没有向代码托管平台、论文仓库或登记系统公开提交。
