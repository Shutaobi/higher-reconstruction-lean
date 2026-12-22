# Higher Reconstruction：独立 Lean 数学忠实性与架构审计报告（第一轮，2026-12-22 21:47 北京时间）
审计目标是判断论文 v1 中原创推理在何种语义和信任边界内得到检验，不是增加证明行数。以下分清纸稿、源码、既存产物、当场声明查询和可复现编译。主审集中通过 SSH 对权威 PC 取证，1 名 GPT-6.2 Astra Ultra 协调五名 GPT-6.2 Astra Max 交叉审计；历史状态记录与当场结果分开。未修改任何 Lean 源码或项目文件，不迁移、不清缓存、不删除、不重编整库、不发布。此前已授权的后台链接去重在本轮开始前结束。
## 1. 执行摘要
**确有原创、可辨识、在现存 Lean 环境受核查的数学子结果；没有证据支持『论文 A–D 的所有内部推理已完成』。** 最强独立结果不是简单装配：对原 D₅ 参数族，模普通四变量极大理想第 23 次幂，即 22-jet，允许所有坐标自同构及单位，接触等价当且仅当参数相等；完成局部基环同构也区分参数。相比之下，基线同名 2.1 只拼接四个已给映射；后续 #10604 是更强的、真接上原始对象比较的条件性终点。建议针对实际终点整合，不必推倒全部代码；此次没有证明论文有反例。
## 2. 库存与磁盘
权威 Windows/WSL ext4 根已认证；Lean 4.24.0，编译器 commit 797c613e…，项目根自身非 Git 仓库，不将编译器 hash 冒作项目 commit。依赖锁 mathlib f897ebcf…，基线 Mathlib 对象存在；当前对应源码 checkout 未证实，不能说依赖丢失。E 未切换为权威。Windows C 约 46.75 GiB 可用，不能与 guest 930.05 GiB 混同。一次 150.46 秒只读采集，逐文件读前后稳定、无采集错误，不是原子整盘快照。源清单 43a60c0c…ee26f2a，排除依赖/工具链/缓存、9,262 个 imports 目录、目录符号链与非普通文件。37,610 个普通 Lean 路径，3,170,345 物理行；23,028 种不同整文件内容，2,159,660 行。基线 5,789/705,044，调度历史 14,294/973,159，六主要暂存区 15,720/1,051,363。六区：entry 3,129/203,802；fixed 2,946/168,359；d5 2,386/187,711；general 2,356/146,640；integrate 2,546/192,911；marked 2,357/151,940。按路径归属不是作者身份，不证实是否人写、AI 写或应废弃。788,248 条 .olean 路径逻辑大小 421.85 GiB，首次计入独立 inode 分配块约 7.03 GiB；差额不是可回收物理空间。六大区合计的“百万行”规模属实，并不等于证明工作量。
### 补充：清点边界、精确统计与版本指纹
- 权威根：PC WSL 的 `/home/shutao_bi/.local/share/higher-reconstruction-lean-v76`。Git 根/HEAD/branch：实际 `git rev-parse` 返回非 Git 仓库，故**不可从 commit 复现整库**。Lake 锁文件可读，Mathlib 锁定 `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`；不是当前完整 checkout 存在的证明。
- 4.24.0 编译器 commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`。冻结基线为 `migration-full-20261217-zPfwUZyT/ready/`，其 source、objects、PROJECT_SOURCE.tsv、OBJECTS.tsv 实际存在且读通；冻结对象清单不等于当前全项目。
- 37,610 个源路径内，词法 declaration 候选计数（包含可能在注释中的文本、不能代替 Lean 环境）：theorem 141,459；lemma 5,875；def 53,573；abbrev 9,768；structure 2,220；instance 8,673。按整文件内容去重后 theorem 98,451、lemma 5,852、def 34,821、abbrev 6,094、structure 1,742、instance 6,636。需要全量解析/环境枚举才可报真实声明数。没有 Git 作者历史，不可靠区分人工/AI、未提交/未追踪，均留为未确证。
- 大文件中 V76AllImport.lean 4,381 行（197,883 bytes）、V75AllImport.lean 4,379、V74AllImport.lean 4,376。它们是重复版本清单的典型，并非大规模 proof body 的证据。按实际路径归属的 raw bytes/LOC 不等同于独立数学贡献。
- 21:27 实测 dedup 退出 0（DEDUP_OK），62,994,994 条链接扫过、62,974,332 条等目标链接被合并，WSL 内部释放 257,893,339,136 bytes；guest 使用约 27.47 GB。C 物理空闲约 50.2 GB（21:45 约 50.0 GB），E 空闲约 506.44 GB，E 镜像未挂载。这是空间改善而非证明改善；不擅自压缩 VHDX。

## 3. 导入和依赖图
冻结基线 5,664 个模块、10,109 条词法项目边、257 个不同外部导入名；此次算法未检出缺失项目内导入或环，最深到 328，所有相应 .olean 存在，未据此认定其新鲜。默认入口直引 1,213 个，传递可达 1,284 个；4,380 个不在该入口内，不是 4,380 废模块。实际 #10604 使用的 DiagonalSelectedTwOriginal 仅词法闭包即 3,098 个，至少 1,814 个处于默认之外。条目实况：#10604 → #10240 + 基线 DiagonalSelectedTwOriginal；#8819 组合 #8748 的原对象链和 #6391 的恢复（同域）；FixedPhiSpine → FixedPhi / FixedPhiDual / 固定系数正规化 / Spine；D5GeoChosenSeparation → D5GeoChosenAgreement + D5GeoJetDetection。研究入口、曾编译过的文件、默认 root 与使用到的声明四者不同。静态边不替代每次查证实际 search path、setup、私有 .olean 部件和作用域。
**实际已观察的依赖示意**（箭头指向被依赖；不是完整 10,109 边的图）：

```text
10604 original_conditions_from_actual_native_ObjectLH21
 ├─ 10240 selectedLHActualObjectLH21
 └─ DiagonalSelectedTwOriginal
     └─ DiagonalSelectedTwCycle.four_conditions
         └─ DiagonalSelectedTwActual.regular_to_contact

8819 actualGivenPerf_recoveredFromPrintedLiteralEnds21
 ├─ 8748 actualGivenPerf_frozenPrintedLiteralPrimitiveEnds_of_named21
 └─ 6391 recovered_from_literal_primitive_ends31

FixedPhiSpine.fixedPhi_from_duality
 ├─ FixedPhiDual (finite-free dual frame)
 ├─ FixedPhiNormalization / FixedPhi
 └─ Spine.theorem_4_3 / three_extension

D5GeoChosenSeparation.counterexample
 ├─ D5GeoChosenAgreement
 └─ D5GeoJetDetection.detect
     ├─ D5GeoJetIntrinsic
     └─ D5GeoJetContact.contact_iff
```

root 的 1,213 个直引远大于其他任何单模块：第二位 DiagonalSelectedTwTransit 14；FRPresent（11）、BarDesuspension（10）是当前词法图的高 fan-in 例。OddRoofDRFormsAngular、NQQuotient 深度 328。默认入口并非整体集成目标，建议版本清单必须明确固定实际入口与对应 artifact。静态图尚未完整解析每个历史 overlay/setup、import 中的宏或所有 transitive 已加载对象，故该报告不宣称完整软件供应链证明。

## 4. 跨团队重复、运输与不兼容
整文件逐字一致额外占 1,010,685 行/14,582 个路径（31.88%）。其中 897,961 行是跨细分目录桶的相同文件，不能算各组独立重复发明。最大的 15 个文件全为 V62–V76AllImport，合计 65,351 行/基线的 9.27%；版本 hash 各不相同，不能靠内容去重消除，不是十五份大型原创证明。实际两个 DG API：HHCOSInput.AlgebraDG 和 OGAmbient.PCDual.Ordinary.DG 对负分次、底环直和、微分与乘法的数据表示不同。不是定义相等，也没有仅凭名字得到的全体双向等价；已有实在的定向翻译：NRModel.regrade (18)、reverseEdge (46)，NRPath.trim (62)、trim_comm (65) 从非正模型出发，经好截断，得 Ordinary.DG 的 zigzag 并兼容 i≤0 的上同调。这个源码证据没有单列现场探针，也不等于无条件全局等价或自动保留每种 marking。ContactExteriorTensor.Complex 的单一 d²=0 空间与 D5GeoParityComplex.Complex 的双奇偶分量也不该强并：仅偶部一维与仅奇部一维在忘分次后同构，奇偶保持同构则不成立。可复用忘却后的平方零引理，不擦掉奇偶信息。正例：FixedPhiSpine 真的给出 Spine.FixedCriterion；#10604 精确使用 #10240 的两对象接口，不是靠文件名认亲。其他共享对象如 Bar/HH/MC 的同名不能代表已证冗余或不兼容；已查范围之外留待证。
## 5. 论文语义忠实度
按冻结 PDF（9f4bb0f8…）和 TeX（46ffa31d…）核九处原文。2.1/7.8 不标记，4.3 固定整个截断 A∞ 映射 f，5.3 固定 H⁰ 上给定 φ，7.5 只要求调节一个 σ∈Aut(A)，8.1 要求带所有乘法的分次代数比较而非 dg 拟同构。标记、域、完备性、奇偶、contact vs right 等价、full algebraic dual、同一对象都是结论的一部分。不得把导入标准公理清单当作这些等价关系定义正确的证明。
## 6. A–D 信任账本
A：Spine.Classification 的 reduce/primitive/recover/contactJets 是 Π-绑定或结构字段，非 Lean 内核列出的全局公理。#10604 消掉 mixed=ShiftTransferAt：#10240 对同一对对象的每个 S、给定 UnitSDR S 构造八项 all-word 签名和严格单位/投影关系；selected_on_perfect 在同一原始 p 上用 mixed a.rows.some，这个旧缺口已在正确层次闭合。正向 regular_to_contact 仍收 LHInput/TransferAt、几何图表、Hoch、CF/DR/analytic/descent 等；按精确调用及论文逐项区分引用文献与内部适配，不把 roots、kn 等其他箭头的输入全部算正向缺口。C：Postnikov.critical/later/taylor/preservesExt、矩阵与 bimodule top 的识别和临界提升须落实到真实 Q₁,Q₂，已有兼容无穷塔及稳定有限系数拼合。B：recovery_5_3 接受准则，但 fixedPhi_from_tower/duality 从共同 s.restrict 和显式 Stages/Postnikov/双对偶框架构造准则；真实 NCCR、坐标、同一类/模、商与生成性不能用 Stage 参数名代替。D(i)：SingleCurve.models、support、brownWemyss、homogeneousJets、ginzburg 等须与几何实现/文献假设逐个对接；未标记分支不是错误。D(ii)：Jets22.detect 不以 separation 或几何框架为输入；Moment.Disk.counterexample 则需要 MarkedData、Path、AR/LD、Booth、Over；Spine.corollary_8_5 以 8.1 的 separation 作前提，是后续轨道推论。标准基础 [propext, Classical.choice, Quot.sound] 与显式文献、原创新推理、未追踪假设分别记录。现有五次定向导入共 19 个不同声明标准-only；不排除其他目标/产物不同。裸文本 sorry=3、admit=26、axiom=165，声明候选 axiom=5（整文件去重后 3），不等于对应个数的 Lean 逻辑缺口。引用 CF A.4/A.5 不自动证明论文的 Laurent/奇 Clifford 适配，DR 2.2 不自动给严格同端逆；没有逐条核实现有所有引用假设的项目级外定理白名单。
### 文献输入、原创新推理及待认证边界（按实际字段而非名字）
以下为当前关键入口的审计账本（不是全面核完文献的白名单）。引用编号来自冻结原稿和基线 ASSUMPTIONS.md；尚未逐一证明其 Lean 解释完全满足文献前提。以下未认证的原创适配须保留为内部缺口，不得改名为 external axiom。

| 输入组 | 原稿引用/形式入口 | 归属及当前证据 |
|---|---|---|
| A 2.2–2.5 | Dyckerhoff 6.3、PV 2.3.1/4.3.1、Lowen 3.11–3.13、Takahashi 6.6；Hoch.Uniform、BRTVon、SupportModel | 文献中的比较和支撑结果，与本稿 absolute HH、特征映射、原始 residue corner 的实际模型区分；8748/8819 已构造 conditional literal dg zigzag，尚需证明所给 Uniform 与其余字段适用。 |
| A 3.1–3.2 | Smith Thm 3、Cattaneo–Felder A.4/A.5、Dolgushev–Rogers 2.2、Tu §§3.4–3.5；cf/DR22/DRComponentInput、Universal、ChevalleyOpen、AffineNullstellensatz | 文献定理可以命名输入，但多项式/绝对 Hochschild 经 Laurent、奇 Clifford、过滤迁移、gauge path、域下降皆有本稿内部义务。当前已验 Native ObjectLH 和残余 dg zigzag；尚未封闭严格跨势 contact 的全部链。 |
| A 2.1(ii)–(iv)、4.2 | Knörrer Thm 3.1，Takahashi 6.6；Booth Thm 6.4.6、7.1.1；Hyperbolic.Periodicity、GeometricAt、QuotientRoute | 文献周期性及支撑原理；原 dg 版本、同一 M 的 per/thick 和有限 End 限制需配对。严禁把仅孤立情形的 Booth 7.2.3 直接用到非孤立。 |
| C 4.3 | Spine.Postnikov.critical/later/taylor、splitSemisimple/preservesExt；CriticalCorrection 以及 Bar 入口 | 临界临时扩展、HH 消失适用于左有限双模、自然的 Ext/Top 识别及同一 f 的实际 correction 为本稿重要证明，不以这些字段本身算已证。 |
| B 5.1、5.3 | Booth 7.1.8，Iyama–Wemyss Prop.2.20/Thm4.3/Cor.3.7(1)，Stacks 0AAK；CYPair、DualFrame、Stages、FixedPhi.Change 针对 φ | 外部对偶和局部对偶可精确命名；从 H⁻¹Q 到本稿内蕴 ω、双侧作用/残数正规化仍需实际构造。finite-free adjoint/endScalars 和指定 φ 组合已现场验证。 |
| D(i) 7.5–7.8 | Brown–Wemyss 单曲线列表，Keller–Yang Lemma2.9，Van den Bergh 普通/完成比较；MinPres、BouquetModel、SingleCurve | 7.5 真实 homogeneous-kernel 模型有条件识别已验；分类、模型实现、普通 dg 比较以及共同几何 κ 仍须对原态射核查。 |
| D(ii) 8.1 | MarkedData, AR, LD, Booth, Over, Path；Jets22.detect | 几何实现/标记/奇偶乘积需确证；分离本身不再作为前提。原 22-jet 分离完整原方程子句当前源码通过；完成基环 iff 同时已实际导入验证。 |

实际定向 grep 基线加六个 staged-hr62-*，12 处 suspicious term 命中均属于注释/英文说明（含一处 historical synthetic sorry 的说明）；该范围未发现这些关键字作为待证 proof term 的明确证据。不能由此否认其他历史目录中存在 custom axiom 或遗漏：整体词法计数与 19 个被查询 FQN 的真实公理清单是两件事。Lean 4.24.0 的 `Lean.trustCompiler` / `Lean.ofReduceBool` / `Lean.ofReduceNat` 为需单列的 trusted evaluation 机制，19 个已观测声明的公理清单未出现。结构字段中的假设仍需单列；opaque 不自动等于 axiom。

## 7. 九项目标的可验收矩阵
| 目标及原页 | 已查的正面结果 | 尚不能升格的边界 |
|---|---|---|
| 2.1 A，p5 | Spine.theorem_2_1 (206–229) 可组合；原条件 #10604 及 #10240 已查，如上 | 基线本身语义显著弱；尚未证明所有原对象在任意 alg closed char 0 域上满足全部输入；不可报“相对完成” |
| 2.5，p10 | #8748:22–52 真在原两个 supported 范畴的同一个未标记等价 p 上构造两个 fibre packet 和 chosen-twist probe，拼成 literal primitive End 的 dg zigzag；#8819:19–25,47–53 把它接入 #6391。三项现场导入 exit 0，23.89 秒，仅标准公理 | 不是假定 F(k)=k′，也不止 H⁰/Morita。Hoch.Uniform 及处理原对象的命名输入仍需来源账；此 same-field 链本身不能覆盖所有域或所有 2.5 分支 |
| 3.1，p12 | #6391:21–28 经 HExt.from_primitive 由 literal End 的真正 dg zigzag（奇支另给 √−1）得到 Recovered：残余变元数、奇偶、split/deep 数据、残余模型 dg zigzag；ContactPolyvectorPath.residual_contact_of_gauge_path:62–87 另从完整 ODE/adic/weight 路径构造 g 和单位 | Recovered 不是 contact；HHBarCharHExtPolarFinite.Split.residual_contact:68 是同一势对自身 normalization 的 contact。在已查范围，未追出从原残余模型 zigzag 供应确切 gauge path 的完整链；须保留 omitted/h=0 及奇偶分支 |
| 4.3 C，p18 | Spine.theorem_4_3:524–532 及 TaylorLimit.from_chain:462–492 真保留 f，拼成满足 ρg=f 的 full lift | 临界/高阶 lift、截断和两组 Q 的 Ext/Top 识别仍是接口；一般命题部分验证 |
| 5.1，p24 | FixedPhi.DualFrame.adjoint_spec、endScalars 在有限自由配对框架下有实证明与现场回执 | 尚未认证从实际 modifying generator 的 H⁻¹Q 到内蕴全 k-线性双对偶及其双模作用；框架数据不能直接算结论 |
| 5.3 B，p26 | HigherReconstruction.fixedPhi_from_tower/duality 真给出指定 φ 的准则；Spine.recovery_5_3:704–713 提取复原结论 | 准则的真实几何实现、内蕴系数及 generation 未统一认证 |
| 7.5，p33 | PCDual.GZ.Literal.literal_common_recognition:35–44：同一齐次 kernel 极小表示、两 literal bouquet 给普通 dg zigzag 及 σ（不假设两个势都齐次） | 模型覆盖、公理输入 Chevalley/Nullstellensatz 的适用以及所有几何额外结论未随这条证明自动成立 |
| 7.8 D(i)，p34 | Spine.corollary_7_8:729–742 区分有限与无限两支；后一支正确不保所给 marking | 给定几何态射产生完整 SingleCurve/支撑/生成/识别数据尚未认证 |
| 8.1 D(ii)，p36 | D5GeoJetDetection.lean:22–33, Jets22.detect；D5GeoJetContact.lean:21–48 证明原 D₅ 族任意 ordinary m²³ 代数自同构+单位不能混淆参数；Local.BaseRing c≃ₐ Local.BaseRing d iff c=d | 原始指定方程系数、P_c、F_c、G_c、q/t 皆已逐项对齐；此子句有 实质性原创验证。另一个 graded 比较有真实条件性证明；所有 c 上同一标记 crepant resolution/比较的几何存在性尚未随 detect 认证。8.5 非 8.1 |
**完整论文命题验收**：九项均标为「部分验证」，2.1/4.3/5.3/7.8 的早期 Spine 入口若单独当作原命题交付则属于「已编译但语义不足」，不可把早期入口的不足推广到后来已查到的更强实现。8.1 的 22-jet 与 ring-separation 子命题可单独标为「数学忠实、所查产物标准公理且 contact 文件当前源码局部通过」；整条 8.1 仍部分验证。0/9 获得这次独立审计的完整论文级无条件或仅文献输入的验收证书，不是 0 项原创新推理完成。上表为每项可见的最强层次；负结论一律限定所查目标、闭包与范式，不称整个历史树没有后继证明。
## 8. 数学风险与最有意义的发布候选
最高风险：把内部桥梁借 record 或命名的文献接口变成假设；跨域丢掉原始两个对象；误把 gauge path 的终段当 unmarked dg End 恢复；混淆普通 m²³ 和加权阻碍；相信有 marked 数据就等于给出几何实例。8.1 中后两风险在有限 jet 子句已由真类型排除，不能笼统否定。首选单独验证并打包 Jets22.contact_iff：35 个项目模块、7,251 个换行、21 个不同外部导入名；全 detector 80/11,156；含条件几何比较的 counterexample 达 1,182/120,556。平方零或对齐算术虽小，不是最有数学价值的首选。已在现存依赖上独立重放当前 D5GeoJetContact.lean 单文件，前后来源 SHA 一致（beb8…），lean -j1 不输出对象，退出 0，10.98 秒，峰值约 2.05 GB。这比导入旧对象强，但不是 35 模块隔离重建；当前没有许可公开上传。
## 9. 工程风险与构建
状态文件 census：16,954 条，8,829 条 local_pass 记录 rc=0、standard 标志和 object digest；4,719 failed、3,232 gated、154 pilot_limit、19 写着 running（现场未见对应编译进程），另有损坏记录。100 个事先确定抽样的成功产物 hash 经核验 100/100 相同；不能外推成功率或源码新鲜度。历史成功样本中位 2.5s、P95 13s、最长 113.8s；RSS 中位约 2.716m KiB、P95 3.506m KiB。这支持确实有实跑，也说明并发 CPU 不是可证明性瓶颈。10 个零字节 .lean：#10612–10619 八个和两条 staged 路径；BUILD_STATUS 有 NUL，个别 runner/exit 为空。不读出『十项数学失败』，不凭空归咎去重。已记录的 .olean 磁盘 hash 不等于 Lean 内核重验每个已导入常量。源/库因果需真实提交或源 digest + 依赖选择与 receipt；把当前可正常导入的旧 .olean 称作『当前源码已重建』是错误。
**当前源码局部复验（不是全闭包）**：
- D5GeoJetContact.lean：`lean -j1`，只装载冻结基线的已有依赖，未输出新对象；退出 0，10.98 秒，峰值 2,050,232 KB；前后 SHA 相同。
- #10604 的 DiagonalSelectedTwOriginalNativeLH21.lean：固定该 job 的现有 overlay；`lean -j1 -DwarningAsError=true -DmaxHeartbeats=220000`，不输出新对象；退出 0，19.98 秒，峰值 3,648,028 KB；现场重新打印 actualNativeShiftTransferAt21 与 original_conditions_from_actual_native_ObjectLH21 的标准三公理。原输入依然必须实现。
- 五次导入观察共 19 个不同声明的现有产物：3+6+2+5+3。两项现有源码另行复验，#10604 新打印一个此前未单独列出的 FQN，不重复计数。全项目未作干净重建。没有任何一条 status 的 `local_pass` 单独被升级成论文级 conclusion。
- 建议资源守卫：WSL 实测 24 logical threads、内存 24.60 GB，复验前约 23.24 GB 可用。先单编译 worker；每个轻小任务可共享只读固定依赖，但源闭包重放避免多套 overlay；保持至少 6–9 GiB guest 可用内存及至少 20 GiB C host 可用空间（按实际余量重新评估），记录完整 PID/日志/退出码/源与对象 SHA。超时/资源退出与 Lean 数学失败分开。基于实际依赖拓扑和内存再调度，非 CPU 全核盲目并行。

## 10. 目标架构
目标：源单一权威、外部输入注册簿、按共同接口组织基础与章节实现、显式运输和具体化、再由主定理薄层装配。数学上不同的范畴/复形保留不同 API；先用现成转换，不求一个万能定义。将使某个具体定理可消费的稳定导出与生成的 AllImport、一次性任务、历史试验物理/逻辑隔离；历史保留只读，不能凭看似重复/不在默认 root 删除。每个入口登记 statement hash、paper clause、版本/模块、源/产物 digest、实际 setup/可见声明、端点对象、直接应用的桥和全文逻辑归属。
## 11. 六人协作
审计期：Ultra 统一证据标准、冲突裁决与检查点；五 Max 分别持单一快照的库存/DAG、数学忠实度、重复/兼容、递归假设、资源/复现；真实 PC 只由主控中央取证，不平行扫盘。审计获准后：一人专责原对象/域/信任接口和版本注册，五人按独立可验收产物承担 D₅ 最小闭包、2.1/2.5/3.1 指定输入、4.3 真实 critical lift、5.1/5.3 coefficient 双模、7.5/7.8/8.1 标记几何；每支只拥有自己模块，跨域接口有供给/使用双方和独立验收，不能互相重复造抽象 API。第一阶段原文之外仅允许精确命名且适用的外部输入；不要为保持 6 个活跃而开 6 个全编译。
## 12. 路线与最终判断
P0 审阅报告、不动库；保留有权威源 hash 的快照及损坏样本。P1 批准后在 PC 外置受限 scratch 单编译 worker 重放 D5GeoJetContact 的 35 模块，锁定工具链与外部底库；遮蔽旧同名项目 .olean，核查实际选中的新对象及 proof closure；再做 80 模块的 detector。单文件试跑已成功，绝不先全库 clean。P2 每条主定理只在『原输入 → 原模型 → 已证局部 → 原结论』连接实证后计进度。P3 基于真消费者合并/适配冲突，补出端点清单与功能测试；在未全部跑通前分段公开状态，只能称“部分/相对”并列明外部输入。结论：项目在若干关键方向确实趋于正规的形式化，但尚非可签发全篇的单一可复现产品；规模带有可量化历史和调度开销，不能断言全数必需或全数浪费；最合适的是**保留真成果、有针对性地整合与复现**。审计报告交付后等待作者审阅，不擅自进行重构、移动、删除或对外发布。

---

## 附录：可供作者自行复核的具体证据
**论文**：[公开 v1](https://hexagonmath.org/2612.05975v1)。审计冻结 PDF SHA256 `9f4bb0f8cc8dd8bf82bf924f9529d92c8c1f2dc0d040b7b51620b2a17f9a64e0`；冻结 TeX `46ffa31d5172394a9bfd06ddbe3754bbf4c7f7aa367060c4fcdc5f3a567ff58a`。公开 TeX 与冻结数学正文逐 token 一致；公开 TeX SHA `48fa210540a7fd0cc37d8107f7805e5cb9211896c8afab9f1c86132d7dc7268b`。

**版本清单**（PC 权威项目路径相对）：
- `migration-full-20261217-zPfwUZyT/ready/PROJECT_SOURCE.tsv` SHA `b9b2924d0c71a73840b9d4d95ee23f3c65e986c8624b20b1afe4f86f55832cb7`
- `migration-full-20261217-zPfwUZyT/ready/OBJECTS.tsv` SHA `1dab46915e1a4899acb198c7b48b1d0bd432098c672c4984620b148ec4d69301`
- 本次不含 imports/toolchain/cache 的已读取普通 Lean 源路径与内容哈希清单汇总指纹 `43a60c0cb6a03148094f58e41254ed0512cf3e9bba5c4ed6eaa2b5646ee26f2a`。
- Spine.lean 源 SHA `0dcc1546027e0f7f250322b846eabdda364b72bba3102cbf23db273243467b30`，对象 `324e2d7144867268211e48f9bda317dc7808733f4554aea8b5c8fa5c38b308c7`，对应冻结清单均匹配。
- 10604 源 SHA `c774c8fcb2d7ef273badd7b798c62edfa2711e562fdb4d37c853239217d90fa8`，对象 `f47ebdd5fba076e0a453c6d84b6f27957ace8076be3af6db06511271eabf36b2`；当前 source replay 已验。
- 10240 源 SHA `5d27326a556284e3cb30f4a9aa3f0e2e02c972ff3dab7e7ee5f7a0af7337df61`，对象 `8c04795b5fd5549e81b99aa900455cec9bd03c1e07bd1ddae7d18bcde24726fa`；10604 实际导入链指向此对象。
- 8748/8819/6391 的实际对象 SHA 分别为 `f38d20a34e6f427abdbc734a7a2f92b6bb0462c2cf8eac360759def3a93196b2`、`d53f85ce27bf7be2266c3dc1041aae55d40ec68cb54ab651cb2b64a21c6e0ebb`、`af16d23e437e8366721fcb9f38a6783bb40a34767fcad5c0406667c5278cdf21`。
- D5GeoJetDetection.lean 源 SHA `309713aff1c9102a23044826d65760342969059b2ea1fbcae4c29b11ccbf9eef`，对象 `dc536f4be026afd153b97491a9747a25d3134e02284b96064c9cc2fa5c74108d`；D5GeoJetContact.lean 源 SHA `beb8dfc4038b319cf919c8aaafe4d87f394df9671993818c96fed6a7ae680c5d` 当前源前后同一，已复验。
- GZLiteralCommonRecognition.lean 源 SHA `5454fad27cc2346516a6ddc19d1c148ce2512239a5df354ac110fc3a7b44134e`，对象 `ef001fc96df1fd0796fd9d927b6ef15074b57ee02d8533a09d9e3bbee0b738cb`。
- 10604、10240、8748、8819、6391 为已有 PC dispatch job 目录后缀，报告中的编号均非人为估算进度。其他基线声明的源码位于 `ready/source/HigherReconstruction/`，实际对象位于 `ready/objects/HigherReconstruction/`。
- 10 空文件：8 个末尾波次 10612–10619（有空 runner/status），以及 staged marked 的 DiagonalBRTVOriginalNativeTestDist31.lean、staged fixed 的 D5ActualPublishedClosedFibreSameULocalChartRetract.lean。应先保留，审阅后按其他已验证副本找回，不能因空文件推断理论错误。

**尚未全面完成的审计范围**：所有历史 dispatch overlay 的逐边 artifact 解析、全部声明的编译器导出数、所有近重复数学定义的语义等价验证、每一个实际目标的递归文献适用性检查、逐源洁净重放及真正全量入口构建。上述是明确未验收范围，不将初审报告包装为一个已达成完整复现的证书。目前证据足以确定最值得保留的小闭包、最严重的工程问题和下一轮工作的数学门槛，不能证明论文所有陈述已经正确或者错误。

