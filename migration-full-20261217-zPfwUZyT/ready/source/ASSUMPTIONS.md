# Higher Reconstruction：假设、证明和未接通的接口

**这里验证的是条件推理，不是把论文的几何定理全部形式化了。** 例如，Lean 从给定的两个短正合列的秩关系推出 (4.4)，并在选定坐标中构造可逆修正；它没有证明论文的 Hochschild 复形确实给出那些正合列。下面把这两类工作分开列出。

## 0. 校对基准与读法

- 基准：Shutao Bi，*Reconstruction of Hypersurface Singularities from DG Categories and Contraction Algebras*，**2026-12-15 修订版，49 页**。所有行号指 `Reconstruction_of_Hypersurfaces.tex`，可用给出的 LaTeX 标签定位。
- TeX SHA-256：`46ffa31d5172394a9bfd06ddbe3754bbf4c7f7aa367060c4fcdc5f3a567ff58a`；PDF SHA-256：`9f4bb0f8cc8dd8bf82bf924f9529d92c8c1f2dc0d040b7b51620b2a17f9a64e0`。不要以页数相同的 12 月 14 日旧稿或其 Pharos R10 报告替代。本版 3.2 给出共用的相容 jet 论证，7.1 是推论；5.1 使用非孤立 Auslander–Reiten 对偶与局部对偶。
- **Lean**：在声明的类型与参数下已证明。**稿件输入**：原文自身的论证或其部分结论，仍须数学核查或另行形式化。**文献输入**：原文按该标号引用的先行结果，不表示本仓库已核查原文献全部假设。**模型接口**：从真实的几何、dg、A∞ 对象构造这些 Lean 类型、等价与作用的责任。
- 结构体字段和定理参数是显式前提，不是全局公理。`#print axioms` 只能检查内核依赖，**不能**检验这些前提是否对论文对象成立。判断力度时要同时看 `#check`、结构体字段以及本表。
- 原文约定（323–345）：同调分次为 ℤ，等价与代数映射均 k-线性；dg Morita 取增强的 perfect 范畴；dg 拟同构允许含反箭头的保幺 zigzag。普通代数 Hochschild 上链与连续上链不可互换。文献入口：LH 3.2.4.1、3.2.4.2；COS Remark 3.3、Prop. 3.5。
- 代码入口：`HigherReconstruction/Spine.lean` 中下文省略命名空间 `HigherReconstruction.Spine`；`FixedPhi.lean`、`FixedPhiSpine.lean` 和 `Peiffer.lean` 的入口另标。各章中同名的 `Full` 未必是同一种类型：§4 的完整极小模型同构与 §2 的全奇性范畴比较不可混用。

| 导言结论 | 正文及入口 | 此版本的证明边界 |
|---|---|---|
| A | 2.1 `theorem_2_1`、`fixed_dimension` | 有限 End 限制、相容 jet 与最小稳定化的逻辑；非交换重构与 Knörrer 仍为输入 |
| B | 5.3 `HigherReconstruction.fixedPhi_from_tower` → `recovery_5_3` | 规定 φ 的双向判据、第一段与塔的组合；NCCR、对偶及 dg 实现并未凭空构造 |
| C | 4.3 `theorem_4_3`、4.7 `three_extension` | 秩等式、线性修正、Hopfian 与极限；另有同时修正与双侧 Nakayama；上链模型及消失仍有输入 |
| D(i) | 7.8 `corollary_7_8` | 普通代数同构推出基底同构；一般只给存在某条 zigzag，不认定它诱导原 φ |
| D(ii) | 8.1 → 8.5 `corollary_8_5` | 从基底分离推出轨道分离。8.1 中的几何族、乘法、接触不等价不是由该结果证明的 |

## 1. 从闭点范畴到基底：2.1、3.2、4.2

**范围。** 346–393，`cat:main`：k 代数闭、特征 0，R=k[[z₁,…,zₙ]]/(F)，0≠F∈𝔪²。分裂形式为 Σ yᵢwᵢ + εt² + h(x)，ε∈{0,1}，h∈(x)³，可为零；残余变量中包括没出现在 h 里的变量。既不标定稳定化剩余域，也不固定周期。`Split.positive` 只编码变量总数非零，不负责排除 F=0。

| 正文 / 接口 | 输入或已证明的工作 |
|---|---|
| 2.2 `cat:HH`，423–640 | **稿件输入。** 绝对 HH，经独立的两个周期和对角比较，得到 dξ₀=uF、dξᵢ=uFᵢ 的 Koszul 模型与乘法；HH⁰ 局部，模去幂零理想得 Tjurina 代数。原文借鉴 Dyc 6.3、§6.2，另引 PV 4.3.1、Lowen 2.7、§4.3。不能直接把相对 HH 当作绝对 HH。 |
| 2.3 `cat:evaluation`，641–733；2.4 `cat:twist`，747–846 | **稿件输入。** 特征映射之像为 C，核对 Gerstenhaber 括号封闭；W∈(e)³∩C¹ 的 twist 在 thick(K) 中，给拟同构并按同一个悬挂符号作指数变换。引 Lowen 3.11–3.13、Tak 6.6。 |
| 2.5 `cat:point`，847–1043；3.1 `cat:pointed`，1053–1348 | **稿件输入。** `Classification.primitive` 把复数域上的闭点比较送到原始直和项的 dg 端代数比较，不是假设原等价保留 k。`recover` 由此得变量数、奇偶性及残余接触等价。后者涉及 Smith Thm 3、CF A.4/A.5、DR 2.2、Tu §§3.4–3.5 等及稿件自己的比较。未标定周期时路径方程含 bH 项，不能擅自加强成右等价。 |
| 3.2 `cat:contactdescent`，1395–1467；7.1 `moser:transporters`，2807–2825 | **模型接口。** `Classification.reduce` 需要可数域下降、复嵌入与极小模型换域。`contactJets` 要把复数上的结果变成下降所需的 transporter。`JetData.T/proj/compose/points/stable/interpret` 分别是每阶非空陪集、截断、复合律、逐阶点、像最终稳定、相容族实现为形式变换。**稿件/文献输入**：代数群陪集、Chevalley、Noether 性、有限型点、连续代换与逆的极限。**Lean**：`eventual_point`、`compatible_jets`、`JetData.finish` 从上述条件递归选相容族；不假设原始截断满射。7.1 还要求循环商中闭交换子空间等于各阶原像之交。 |
| 2.1(ii)→(iii)，1349–1362 | **Lean**：`align_pairs`、`Minimal.left_lower`、`Minimal.unique` 由奇偶性及变量数匹配算出两侧补对数 (max(a₂−a₁,0), max(a₁−a₂,0))。只有较低维一侧补对；等维时严格为 (0,0)。`StableIso` 存放真实的 k-代数同构类型 `R₁ a ≃ₐ[k] R₂ b`。**模型接口**：Rᵢ n 须解释为加 n 对后的环，维数为原维数加 2n；`matchForms` 仍需形式单位平方根、换元与对商环的作用。 |
| 2.1(iii)→(iv)→(i)，1363–1391 | **文献/稿件输入**：`periodic` 需 Knörrer Thm 3.1、所有平移上的全忠实性及其 dg 提升。`SupportCut.characterize₁/₂` 用稳定 End⁰ 的支撑等于非自由 locus、Tak 6.6；`action/preserve` 用 k-线性，`restrict` 用 dg 等价限制。**Lean**：`SupportCut.cut` 传递支撑条件；`theorem_2_1` 合成四条件的相邻等价；`fixed_dimension` 消去稳定化。无需宣称闭点范畴就是全范畴。 |
| 4.1 `cat:periodiclocalization`，1493–1553；4.2 `cat:quotient`，1554–1593 | **范围**：M 为非自由 MCM；Λ=End_R(R⊕M)，Q 为杀自由顶点的导出商。**输入**：`QuotientRoute.forget` 从 zigzag 得 dg Morita；`periodic` 用 Booth Setup 6.1.5、Def. 6.4.1、Thm 6.4.6 的非正次数比较及 7.1.1 的 −2 周期单位，再用 4.1 的 perfect 商及幂等完备化。被除去的是同调下有界对象；Hom 消失的负界可依赖测试对象。得到的是 per(L_M) ≃ thick(M)。`cut` 用 M 非自由及 Tak 6.6，先得 thick(k)⊆thick(M)，再截出有限 End⁰。**Lean**：`proposition_4_2` 仅用上述比较与等维结论，不需要 NCCR 的全生成。 |

## 2. 有限 Postnikov 判定：4.3 → 4.7

**范围。** 1594–1661，`thm:audited-postnikov`：此处 k 只需代数闭，Qᵢ 非正、无曲率、严格保幺，Aᵢ=H⁰Qᵢ 各自有限于中心的完备 Noether 局部 k-代数（剩余域 k，可不同）。每个 HʲQᵢ 在 **左** Aᵢ 上有限生成；不要求左右中心作用相等。对所有简单**右**模 S,T 同时有 Extᵖ=0（p>d）。代码写 r=d−2∈ℕ，`P r` 是两个极小模型在深度 r 的**同构类型**，`ρ` 是完整同构的截断。r=0 即 d=2，不误删此边界。A=0 时的非正无同调情形原文 1664–1667 单独处理，接口本身不证明它。

| 正文 / 字段 | 需要什么，Lean 做了什么 |
|---|---|
| (4.2)、4.4 `lem:audited-coefficient-vanishing`，1662–1777 | **稿件输入。** Vₛₜ=Homₖ(S,T)，(a h b)(s)=h(sa)b；归一化 bar 比较给 HHᵖ(E,Vₛₜ)≅Extᵖ_Q(S,T)。先用有限维组成列，再用左中心 𝔪-进商相容解，得到对左有限双模 V 的 HHᵖ(E,V)=0（p>d）。这是完整极小模型 E 上的消失，不是对所有截断 P 的消失。 |
| 4.5 `lem:audited-stage`，1795–1851 | **稿件输入。** HHⁿ⁺²(E,M′)=0 给升至 Pₙ 的**映射**，尚非同构；升起之间差一个 Zⁿ⁺¹ cocycle，而非先模掉 coboundary。需要归一化上链、bar 符号和一元项差值公式。 |
| 4.6 `lem:audited-critical-sequence`，1852–1895；(4.4)，1896–1940 | **稿件输入。** 临界 n=d−1；长正合列 (4.3)、边界对 f 的自然性、各项有限及 f* 比较。`Layer.leftExact/rightExact` 只输入两条维数等式：h+im=ext，im+h′=b，其中 h=dim HHᵈ(P,V)，h′=dim HHᵈ⁺¹(P,V)，im 为一元评价之像的维数，b=dim Hom(M,V)。**Lean**：`multiplicity_4_4` 得 b+h=ext+h′；`Comparison.hhSame/hhNextSame` 和指定简单模双射 e 给 `matrix_iff_multiplicity`、`image_ranks`，没有自然数减法截断。 |
| `Postnikov.compare/splitSemisimple`，1920–1943 | **模型接口。** M=H¹⁻ᵈQ，top=M/(JM+MJ)。按 φ=H⁰f 同时拉回两侧作用，e 必须是由 φ 给出的简单模对应，不是事后重排。分裂半单性与简单双模分类把所有 b 相等识别为 `Nonempty (TopIso f)`。这一步不是在 Lean 里构造半单分解。 |
| 1940–1989，`Comparison.forward/backward`、`Block` | **模型接口。** 选分解 I′⊕C′、I⊕C，并经 f* 统一第二坐标；`Block.quotient` 是自然性给出的第二坐标不变。**Lean**：`Block.repair` 真正构造线性等价 (u,z)↦(u+pr₁t(0,z),z) 及其减法逆（在等秩坐标中）；限制在补空间不变，差落在第一分量。`repair_both` 同时处理正反两个方向。 |
| 1951–1997，`CriticalLift` | **稿件输入。** `Fwd/Rev/unary/revUnary` 是允许的升起与一元分量。`correct/correctRev` 需把所有简单分量的修正同时合成为一条上链，提升到 M′，用 HHᵈ⁺¹(E,ker(M′→top M′))=0 修正为 cocycle，作用回原映射，再对 U=JU+UJ 先右后左用 Nakayama 得满射。可用下方的 `Critical.LiftData.toCriticalLift` 进一步解除这两个高层前提。 `noetherian` 供给复合自映射的核链稳定；`barInverse` 需由一元双射递归构造 A∞ 逆。**Lean**：`hopfian` 从核链稳定及满性推出单性，`CriticalLift.extend` 从双向满射得正向双射，不要求另一个满射就是它的逆。 |
| 1998–2026，`Postnikov.later/drop/taylor/preservesExt` | **稿件输入。** n≥d 后 HHⁿ⁺¹、HHⁿ⁺² 同时消失，复合与恒等之差为边界且一元项为零，供给 `LaterLift.gf/fg`；bar 求逆、限制与 Ext 自然性仍需证明。**Lean**：`LaterLift.extend` 得下一阶；`compatible_chain` 递归保留指定起点。每个 `TaylorLimit.Slot` 是给定元数 l、输入总度 s 的整块 Taylor 映射，`need=l−1−s`；`visible`、`ext` 是截断相容及外延性。`TaylorLimit.from_chain` 显式定义稳定系数、证明任意有限组可在同一阶实现。`realizeFinite` 仍要求将这一有限相容条件转换成完整 A∞ 同构，即逐项核验有限 bar 恒等式与一元可逆性。 |
| 4.3、4.7 `cor:audited-three`，2030–2046 | **Lean**：`theorem_4_3` 证明「存在 g 满足 ρg=f」↔「按 e 的矩阵一致」↔「top 同构存在」；`three_extension` 把两个 δ 矩阵与 e 的单性用于 r=1。由极小模型同构转回 dg zigzag 还要 §1.5 的实现。 |
| 例 4.8–4.9，2047–2084 | **边界。** 4.8 不能删去矩阵或把 P_{d−2} 再少取一层；4.9 用 k((t)) 说明左有限性不可省。`Controls.wrong_label` 与 `matrix_obstruction` 仅检验标签及必要性，不是对这两个 dg 例子的 Ext 计算。 |


### 2.1 临界层的更低层入口：`CriticalCorrection.lean`

直接使用 `Postnikov` 时，`critical` 是参数。要检验升起细节，可提供 `critical f := (data f).toCriticalLift`，其中 `data f` 是 `HigherReconstruction.Spine.Critical.LiftData`。这条路径不另要求已存在正反向满射。

- **模型接口。** `Cover` 中 C,D,E 为 M′ 系数的 d、d+1、d+2 次上链；p、q 为向 top M′ 系数的投影。要求上链层的 p 满，投影和微分交换、微分平方为零。`kernel_exact` 是 4.4 在核系数上的消失：D 中落在 ker q 的闭元是 ker p 中某元的边界。**Lean**：`Cover.lift` 先提起再减去核内原像，修正后仍精确投影到所给上链。
- **模型接口。** `Realization` 需要以简单商的投影为基的坐标；有限个简单标号时上链坐标积就是稿件的有限直和。`ontoImage` 是对各简单系数把一元评价满射到其像；`applyChange/unary_change` 是 4.5 的 cocycle 作用及其在每个基向量上的公式。**Lean**：`prescribe` 同时选出所有简单分量，在 top 上装配**一条** cocycle，再用 `Cover.lift` 提至 M′。基上的等式推出线性映射相等；`all_bijective` 得同一个 F 对所有简单分量均可逆，而不是每个分量各用一个 F。
- **模型接口。** `TopTest` 提供 U=coker(F₁)、V=U/JU、核与像的方向性判据、U 左有限和 V 右有限。`separates` 要求 V/VJ 的非零类有非零简单投影，拉回后给出被预合成映射消去的非零向量；这一步依赖分裂半单双模识别。**Lean**：`TopTest.surjective` 由各分量单射排除这种向量，对 Aᵒᵖ 及 A 依次应用 mathlib 的非交换 Nakayama 引理，推出原一元映射满。未假设 U 右有限。`Direction.correct` 与 `LiftData.extend_of_matrix` 将两方向的修正、核链稳定和 bar 求逆接回 4.3。
- **仍需证明**：实际归一化 Hochschild 复形、核系数消失、简单商坐标及 4.5 的作用公式等确实给出这些字段。这里的 `Cover` 不等于为任意 A∞ 代数构造了整套 Hochschild 理论。

## 3. 指定普通同构 φ：5.1 → 5.2 → 5.3 → 5.4

**范围。** 2085–2113：k=ℂ，R 为奇异、完备、局部、正规三维超曲面，dim Sing R≤1。T=R⊕M 是 basic modifying generator，M 无自由直和项，Λ=End_R(T)。普通 dg 导出商 Q 的 A=H⁰Q，B=H⁻¹Q。**5.3 还要 Λ 为 NCCR**。全部比较都应以同一个 φ 为准；其作用是把 φ⁻¹ 施于每个输入，再用 φω 作用于输出。

### 3.1 对偶、循环子模与第一段

| 正文 / 接口 | 输入或已证明的工作 |
|---|---|
| 5.1 `geom:odd`，2114–2213 | **稿件与文献输入。** A_fl 为最大有限维理想，Ā=A/A_fl，J=rad Z(A)，ω_A=Homₖ(H¹_J(A),k)，(a f b)(v)=f(bva)。Booth 7.1.8、IW Prop. 2.20、Thm 4.3、Cor. 3.7(1) 及 Stacks Tag 0AAK 用在 B≅Ext²_R(Ā,R)≅ω_A。还需证明无限扭模上 Matlis 对偶到全 k-线性对偶、Ā 在 O=k[[t]] 上有限自由，以及留数配对给双模同构 ω_A≅Hom_O(Ā,O)。B≅ω_A 依赖归一化，不把它当成典范等号。 |
| 5.1 末段，`FixedPhiDual.lean` 中的 `FixedPhi.DualFrame` | **模型接口。** 提供商映射及满性、D≅Z(Ā)、O 参数作用、有限基、O 线性对偶坐标和左右反向配对公式。**Lean**：`DualFrame.adjoint_spec`、`unique_scalar`、`endScalars` 经双对偶与中心性，证明满足要求的自同态为唯一中心标量。没有预设其已经是单位。 |
| 5.2 `geom:cyclic-orbit`，2214–2292；`FixedPhi.Actions/Change` | **模型接口。** C=Z(Ā₁)、D=Z(Ā₂) 的作用、两侧兼容、φ 诱导的中心与系数同构、归一化 m₃ 的代表 x,y，以及目标中心仅有有限多个极大理想。**Lean**：构造归一化 2-上链、3-cocycle 与商 HH³；证明 d₃d₂=0，`push_d2/push_d3`、`transportEquiv` 和半线性输运。`FixedPhiNormalization.lean` 证明可把非归一化 f 改为 f(a,b)−a f(1,1)b，保留边界。 |
| 5.2 的单位轨道与升起 | **Lean**：`adjust_unit`、`cyclic_eq_iff_unit` 处理半局部环上的单位修正；`EndScalars.ratio_unit`、`Change.orbit_iff_equation`、`first_criterion` 得「有给定 φ 的 `FirstIso`」当且仅当 φ_*K₁=K₂。**模型接口**：`FirstIso` 是两项极小模型的显式一元和二元数据，包含 δf₂=输运后的 m₃−目标 m₃ 与归一性；`coordinates/compatible` 把实际第一段同构和该表示对应，并保留 H⁰。尚未在一般 A∞ 理论中构造极小模型。 |

### 3.2 由第一段到完整模型，再到基底

1. **原文 2304–2330，显式输入。** BCL Prop. 9.2、Thm 4.26、Cor. 4.29 给同调满态射 Λ→Q；gldim Λ=3 给 Extᵖ 消失（p>3）。Booth 比较与周期性用于逐度有限。IW Lemma 2.22(2)、Prop. 2.19(1)、Def. 2.18 要在正确一侧给出 CY 对偶。代码 `CYPair` 分别输入 Ext³_Q(S,T)≅Ext³_Λ(S,T)、Ext³_Λ(S,T)≅Hom_Λ(T,S)∨、分裂简单模在对角上的 Hom≅k 及非对角 Hom 为零。**Lean**：`CYPair.delta` 由这些线性等价算出 δ 矩阵，而非另设 δ；Extᵖ 消失本身仍须在 §4 的输入中兑现。
2. **原文 2331–2359，显式输入。** `FixedPhi.Stages`：`read/readT/readP` 为三类箭头的 H⁰，`firstH0/fullH0/restrict/restrict_comm` 为极小模型与截断的约定。`U/η/left/right/left_comm/right_comm` 要由 COS Remark 3.3、Prop. 3.5 给出共源 U(E₁) 及右箭头对应 p₂F、左箭头对应 p₁ 的交换关系。反向的 `nonpos/nonpos_X/invariant`、`cutEdge/cut_comm`、`project/project_comm` 保证先 τ≤0、再 P₁，可沿 zigzag 传播并保留 H⁰；`collapse/collapse_comm` 需要把第一段 zigzag 在极小模型上合成为同构。**Lean**：`Zig.cut/project`、`h0_span` 与 `Stages.lift_iff_first` 逐边处理方向，正向实际计算 H⁰(q₂)H⁰(q₁)⁻¹=φ。
   - **更低层入口。** `FixedPhiFirst.lean` 用次数限制、`FirstIso.symm/trans`、`FirstModels.fold_comm` 从逐边的第一段数据合成 zigzag；`FixedPhiStages.lean` 的 `Maps/Trim/UnitDiagram/Passage` 给定各次数的映射、截断保留部分上的交换律及共源单位图。`Trim.preserves`、`UnitDiagram.left_qiso/right_qiso`、`Passage.stages` 验证逐度双射、连通性传播并构造上层输入。实际 dg 截断、COS 伴随及逐边极小模型比较仍需提供。
3. **5.3 `geom:higher`，2296–2368。** `HigherReconstruction.fixedPhi_criterion` 接收 `extend`；`fixedPhi_from_tower` 用 `three_extension` 替换它；`fixedPhi_from_duality` 再由 `CYPair` 和 `DualFrame` 导出 δ 与中心标量。三者不是三次独立验证。最后两者的输出正是 `Spine.FixedCriterion`：对每个 φ，(∃ z, H⁰z=φ) ↔ φ_*K₁=K₂。在 `Spine` 单独使用 `criterion` 时需提供该证明，不能把它再计为本模块内部无条件所得。
4. **5.3 后果。** `recovery_5_3` 从上述判据、`QuotientRoute`、`Classification`、等维和单独的 `generates` 得指定的 zigzag、全奇性范畴比较及基底同构。**稿件输入**：有限投射分解后应用正合函子 (−)e，证明每个 MCM 模都在 thick(M) 中。不要把“thick(M) 恢复了闭点子范畴”误写为“任意 M 都生成全范畴”。
5. **5.4 `geom:isolated`，2371–2395。** 给 A₁ 有限维、有限维时目标 HH³ 为单点（由 ω=0）和两个循环子模非空。**Lean**：`finite_across` 沿 φ 传递有限维性，`isolated_lift`、`corollary_5_4` 得每个指定 φ 都升起，并得基底同构。零子模是 {0}，不是空集。该证明不依赖后文对 JKM 的历史比较。**例 5.5，2447–2491**：A≅k[[s]]，ω_A≅A 非零而 HH³=0，用 4.4 在 d=2 的情形得到。不能反推 K=0 必孤立；例中的几何及 Ext 计算尚非 Lean 结论。

### 3.3 代表元计算不是 5.3 的额外前提

2396–2446，`geom:representative`。这条支线给可计算的 γ，不是 5.3 的逻辑依赖。

- **稿件输入**：由 h-word 商得到 D=Λe⊗_{eΛe}eΛ → Λ 的两项模型。要对实际 Λ,e 解释 `BalancedModel` 的生成、乘法、左右作用、平衡关系。**Lean**：从这些关系得 Peiffer 恒等式和等变性；`BalancedModel.representative`、`gamma_independence` 验证 ∂γ=0、δγ=0 与换截面引起的显式余边界。
- **模型接口**：`PeifferLinear.Extension` 要求 q:Λ→A 满、ker q=im ∂、线性双模作用和上面的等变性及 Peiffer 公式。**Lean**：在域上且 A≠0 时 `choices_exist` 给保幺线性截面和归一化双线性缺陷提升；`bar2_into_cycles`、`cls_independent` 在其上链商中验证类的独立性。测试 `PeifferTest.zero_class/nonzero_class` 是代数控制例，不是几何反例。
- **更低层入口**：`PeifferBridge.lean` 的 `BalancedModel.QuotientBy` 要求 q 满且 ker q 由 xe y 有限和生成，`exact_quotient/toExtension` 从此及平衡模型、标量作用推得正合性与扩张。`Coefficients` 提供 ker ∂ 到目标系数的线性双模识别，`kappa_iff_bar/kappa_independent` 把两种上链商中的代表比较接通。
- **关键剩余输入**：`Coefficients.Transfer` 要求 BKS (5.2)、(5.3)、Prop. 5.4、Cor. 5.7、Remark 5.8 给出的实际二元修正与符号，即 δf=γ−(±m₃)。**Lean**：`signed_class/cyclic_transfer` 证明任意截面都给同一循环子模；`PeifferBridge.fixedPhi_from_gamma` 把此代表接到升起判据。没有用数值测试代替 BKS 比较。

## 4. 非孤立单曲线：§6 → §7 → 7.8

**范围。** 3086–3152，`geom:onecurve`：两个投射、crepant、双有理态射，从正则三维簇到完备局部复 cDV 基底，纤维维数≤1，约化闭纤维为单个不可约 ℙ¹。这里的“普通代数决定基底”不是“所有规定 φ 都可升起”。

| 正文 / 字段 | 输入或已证明的工作 |
|---|---|
| 6.1–6.4，2546–2721，`thm:ordinary-completed-bridge` | **稿件输入。** eΛe=R 完备 Noether 局部，Λ 模有限；6.1 普通与完备 bar 比较，6.2 非正伪紧 dg 的连续拟同构在 h-word 构造下不变，6.3 有限维箭空间、极小完备张量模型删顶点，6.4 拼出普通 dg zigzag。不得把所有普通 HH 直接改为连续 HH，也未假设 A 有限维。 |
| 6.5，2735–2765，`geom:ginzburg` | **文献/稿件输入。** HKauthor Thm 3.12、VdBCY Cor. 9.3、Thm 10.2.2 与 §10.3 给伪紧 3-CY 和极小完备模型；结合 6.4 及删顶点与循环导数相容。对应 `SingleCurve.Pair/models`，即给出两个有共同普通代数的增强模型，不是直接给出它们间的右等价。 |
| 7.1–7.4，2807–2985 | **稿件输入。** 7.2 要闭 Jacobian 理想相等且 V−W∈π(𝔫I)，有限阶切空间与轨道论证引用 HZtrace Lemmas 2.14–2.15、4.3 和 HZ §3.5。7.3 用正权齐次**理想**、循环 Euler 及闭性推出差值条件，不要求两个势都齐次。7.4 要极小阶≥3 的表示，普通同构提升为代换后仍会再作调整。**Lean**：`JetData.finish` 处理 7.1 相容极限，前面的逐阶结果仍要交给 `homogeneousJets`。 |
| 7.5 `geom:recognition`，2989–3037；7.6 `moser:divisorforms` 与 7.7，3046–3085 | **范围。** 完备局部 Jacobi 代数有正分次，零次为 k，权分量有限，极小连续齐次表示，正权拓扑与根基进拓扑相同。**Lean**：`TwoLoop.admissible` 检查 x²y+y²ʳ⁺¹（r≥1）、x²y、x³/3+xy³ 的最低阶和权 (r,1)、(1,1)、(3,2)。**输入**：从齐次表示到模型的逐阶右等价；`oneLoop` 单独要求 k[[y]] 的极小势为一环零势，不能以两环二次 x² 代替；`ginzburg` 需 KYang Lemma 2.9 等把右等价转为普通 dg zigzag。没有形式化 7.5 的一般模型分类。 |
| 7.8，3086–3152 | **文献/稿件输入。** Murayama Thm A(i)(a)、Def. 2.5(iv) 用于高阶消失；VdB Thm A、B、Prop. 3.2.10、Cor. 3.2.11 及 IW Lemma 2.23 给 tilting/NCCR。局部化非自由 locus 得 Supp A=Sing R，故 `support₁/₂` 是有限维当且仅当孤立。非孤立时 `brownWemyss/listed` 要 BWclass Thm 9.2、Cor. 9.4(2)(b) 的分类及参数换元。**Lean**：`corollary_7_8` 分有限维与非有限维，前者走 5.4，后者走 `SingleCurve.unmarked`，共同输出某个 zigzag 与等维基底同构。 |

## 5. 多曲线反例与轨道：8.1 → 8.5

- **8.1 `d5:counterexample`，3247–3280**：D₅ 族、其正则 crepant 解消、常值的普通代数与保留所有乘法的分次代数，以及 R_c≅R_c′ ⇒ c=c′，均不是由 `Spine` 推出的。特别是改变 t 的 ℂ-代数同构不等于保持 ℂ[[t]] 的同构。
- **稿件输入**：§8.2 的几何实现；8.2 `d5:central`，3515 起的中心性、平方零、t²z=0 及 cocentre 等式；8.3 `d5:momentlift`，3589 起的中心参数及箭头提升；§8.4 的奇次双模和奇奇乘法；8.4 `d5:obstructions`，3926 起的两个非成员条件；§8.6 对任意形式接触变换的权过滤控制。有限截断证书与这些全命题的证明是不同任务。
- **8.5 `d5:first-postnikov`，4285–4306**：给出标记 α、α′ 及 β∈Aut(A)，`functorial` 要求系数换元在 φ=α′⁻¹βα 下满足 a′(φ_*x)=b(a(x))。`corollary_8_5` 用 a′ 的单性消去标记，由指定 φ 判据、4.2 和 8.1 的基底分离推出 c=c′。该推理不假设 φ=恒等，也未从 H*Q 自行推导分离性。

## 6. 应如何理解检查结果

- **有意保留的区别**：射影系统逐层非空不等于每个原始截断满射；等维时才去掉稳定化；全奇性范畴、thick(M)、闭点子范畴三者分开；有某个比较、存在诱导给定 φ 的比较是两个不同结论。`Controls.jets_not_surjective`、`wrong_label`、`matrix_obstruction`、`unmarked_not_specified` 是这些接口的回归测试。
- **最值得接着查的三处**：2.5→3.1 的无标记原始角比较；4.3 中实际归一化上链是否满足临界层的核正合性与作用公式；8.1 从有限 jet 障碍到不受限接触变换的排除。这里的“未形式化”是证据边界，不是已经发现反例或推理漏洞。
- **复核命令**（项目根目录，Lean 4.24.0）：`lake build`，再运行 `bash scripts/verify.sh`。要看具体前提，建一份临时 Lean 文件，先写 `import HigherReconstruction`，再写 `#check HigherReconstruction.fixedPhi_from_duality`、`#print HigherReconstruction.Spine.CriticalLift`、`#print HigherReconstruction.Spine.Classification` 等，用 `lake env lean <文件名>` 检查。结构化参数不会出现在公理名单中。

