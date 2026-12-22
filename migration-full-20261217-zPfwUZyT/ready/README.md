# Higher Reconstruction · Lean V76

这是一份在 PC 上复放的冻结工程，不代表论文的全部内部推理已完成。
`source/` 含全部 5,789 个冻结版 Lean 源文件和项目清单。
`objects/` 是合并后的唯一搜索根，含 7,850 个逐文件校验过的缓存对象。
不包含论文原文件，也不重复打包现有 Linux x86_64 Lean 4.24.0 工具链。

## 在 WSL 复验

在解包目录运行（第二项改成你的固定版 Lean 可执行文件路径）：

```sh
bash verify-lean.sh /path/to/lean-4.24.0/bin/lean
```

这个脚本不安装任何东西。它先核验 Lean 可执行文件，再检查所有冻结模块的导入和标准公理审计。
在 PC 的原迁移目录里，若当前目录为 `ready/`，已有工具链可用 `../../toolchain/bin/lean` 指定。
校验对象或源码时，`OBJECTS.tsv` 与 `PROJECT_SOURCE.tsv` 每行为：相对路径、字节数、SHA-256（用 tab 分隔）。
`VERIFICATION.json` 记录本次复验；`SOURCE_EXCLUSIONS.txt` 列的是四个含不可移植路径的旧记录，不涉及 Lean 源码。
`checkpoints/candidates_v130_v131/` 的两个候选文件不参加冻结版验证。

PC 上较新的独立检查点（v134、DataLift、CrossPiZero、D5）仍在原来的独立目录，未覆盖，也未混入 V76。

