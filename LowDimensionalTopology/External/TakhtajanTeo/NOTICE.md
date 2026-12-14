# Takhtajan–Teo 形式化代码来源

选取自 [xiaodaonaoyangyang-prog/takhtajan_teo_wp](https://github.com/xiaodaonaoyangyang-prog/takhtajan_teo_wp/tree/8f343944cb72613d5e5b76e23e6717ee06079637)，固定版本为 `8f343944cb72613d5e5b76e23e6717ee06079637`，按 [Apache-2.0](LICENSE) 发布。感谢原仓库贡献者；保留原数学命名空间与源码中的原始归属。

| 本地文件 | 原始文件（均在上游 `TakhtajanTeo/Ch1/`） | 选取内容 |
| --- | --- | --- |
| `Ch1/QCVariationPlane.lean` | `QCVariationPlane.lean` | 实际归一化拟共形解的参数变分、Fréchet 导数及反射相容性 |
| `Ch1/HalfPlaneVariation.lean` | `S1_5_Variational.lean`、`S6_HyperbolicMetricVariation.lean`、`WRegFoundation.lean`、`Eq124General.lean` | 半平面变分积分、调和系数及同一归一化解的识别 |
| `Ch1/TwoParameterHolomorphy.lean` | `QCVariationPlane.lean`、`S7FirstVariation.lean` | 局部有界双参数全纯族的联合导数 |
| `Ch1/EichlerWirtinger.lean` | `L613.lean` | 已给定全纯原函数表达式的 Wirtinger 导数 |
| `Ch1/DiscHarmonic.lean` | `S8_FiniteDimensional.lean` | 圆盘上有界调和 Beltrami 微分的定义 |
| `Ch1/DiscNormalization.lean` | `../Basic.lean`、`S8_FiniteDimensional.lean`、`S1_1_TeichmullerTheory.lean` | 圆反射、圆盘系数延拓与归一化解，以及反射相容性给出的圆盘保持；MRMT 组装使用本项目已有 LiZhongQC 接口 |
| `Ch1/DiscFuchsian.lean` | `S1_3_Fuchsian.lean` | `SL2C`、`mob`、`IsSU11`、`IsFuchsian` 的原定义；实际 Cayley 群适配的证明由本项目给出 |
| `Ch1/DiscFundamentalDomain.lean` | `S8_FiniteDimensional.lean` | `IsFundDomainOn` 的原定义；同一基本域的 Cayley 运输由本项目已有测度和群作用接口证明 |

| `Ch1/DiscFundamentalCalculus.lean` | `../Basic.lean`、`S1_3_Fuchsian.lean`、`S1_4_ResolventCore.lean` | 原双曲密度、离散矩阵群可数性、SU(1,1) 范数与逆作用、Möbius 作用的 ±I 识别及完整换元证明；复 Jacobian 使用已有 LiZhongQC 接口 |
| `Ch1/DiscFundamentalComparison.lean` | `FundDomainDisc.lean`、`FundDomainReflect.lean`、`ResolventGammaMass.lean` | 按不同作用计数的圆盘展开、基本域分割及双曲面积独立性的完整证明；`IsFundDomainD` 通过定义相同的既有 `IsFundDomainOn` 表示 |
| `Ch1/DiscFundamentalReflection.lean` | `S1_1_TeichmullerTheory.lean`、`S1_3_Fuchsian.lean`、`FundDomainReflect.lean`、`S8_FiniteDimensional.lean` | 原反射换元、外域到圆盘的基本域运输、所选 `fundDomain`／`fundDomainOn`／`hypArea`／`IsCofinite` 定义；反向运输删除零单点及所选面积装配由本项目在同一证明上适配 |

| `Ch1/DiscPeterssonPairing.lean` | `S1_3_Fuchsian.lean`、`FundDomainDisc.lean`、`S8_FiniteDimensional.lean` | 原普通积分的基本域独立性及 `IsGammaInvD`／`quotIntD`／首槽线性 `innerGamma` 定义；同一自守方向在任意真实圆盘基本域上的配对识别由本项目装配 |

| `Ch1/DiscWPDefinitions.lean` | `S8_FiniteDimensional.lean` | 原 `harmonicProjD`／`RnmD`／`gGamma` 定义，保持同一所选基本域的实际 `wD` 变形像；零点归一化和零点配对装配复用本项目已有唯一性与积分接口 |

| `Ch1/DiscAutomorphismKernel.lean` | `S8Gamma85.lean` | 原有限 Blaschke 核恒等式 `s8g_c_mob` 的完整代数证明；本项目用它消去同一原系数的实际两种圆盘归一化之间的自同构 |

| `Ch1/DiscHarmonicProjectionCovariance.lean` | `S8Lemma84Conditional.lean` | 原 `s8w_proj_inv_elem` 的完整保形换元及四阶核抵消证明适配为两个几乎处处满足真实 Beltrami 相位关系的系数，保持原 `harmonicProjD` 定义 |

| `Ch1/FiniteHarmonicComplexCoefficient.lean` | `S8Gamma85.lean`、`S7Cor79.lean` | 原 `s8g_D4` 使用的系数界与 `s7g_c79_sig` 的实际上下半平面复化系数适配为有限原方向之和，证明真实 Beltrami 界、仿射参数恒等式及原 `normalizedSolution` 在明确小球上的存在；未假设或声称 K3／D4／积分估计 |

| `Ch1/FiniteHarmonicImageKernelBound.lean` | `QuasidiskKernel.lean`、`S8Gamma85.lean` | 原 `r24_lintegral_outside` 的完整四阶极点积分界及 `s8g_c_inner` 的实际像域／反射极点几何步骤，装配到同一有限复化系数的原 `normalizedSolution`；未引入 K3／D4 假设或声称统一 L¹ 界 |

| `Ch1/BanachHolomorphicAnalytic.lean` | `BanachHolomorphic.lean`、`BanachHolomorphicAnalytic.lean` | 原 `bh_line_deriv_le` 的完整证明与全部 `bha_*` 联合解析性证明链合并为一个模块，保留原声明名与完整证明；适配公开模块／导入并清理新版 Lean 的冗余战术尾部，依赖当前 Mathlib 的 Liouville、CauchyIntegral、MeanValue、ParametricIntegral、TaylorSeries，无新依赖版本 |

| `Ch1/FiniteHarmonicSolutionAnalytic.lean` | `QCVariationPlane.lean`、`BanachHolomorphicAnalytic.lean` | 复用原 `qcv_plane_hasFDerivAt`、`qcv_plane_two_param_general` 的参数平移证明与 `bha_analyticOnNhd`，在同一有限复化系数的明确小球上证明实际 `normalizedSolution` 每个空间点的全参数复 Fréchet 导数、联合解析性和实 C∞；未声称空间导数或 WP 积分的正则性 |

| `Ch1/FiniteHarmonicSolutionContinuity.lean` | `WRegFoundation.lean` | 原 Part C（署名下属5）的 `wr_ns_qc`、`wr_ns2_luc`、`wr_ns2_cont` 完整正规族／联合连续性证明适配到同一有限复化系数，使用既有 `ut2_nf_extract` 及已证逐点参数解析性；进一步证明较小闭参数球与紧空间集上的统一像界，未引入空间导数或积分密度正则性假设 |

| `Ch1/FiniteHarmonicSolutionEnergy.lean` | `WRegFoundation.lean` | 原 Part C（署名下属5）的 `wr_ns_qc` 适配为同一有限复化系数在明确闭参数球上的统一真实系数界与 QC 界；调用既有 LiZhongQC `abW_energy` 和已证紧集像界获得实际空间导数的局部统一 L² 界，无 C¹、全局调和 L² 或尾部控制假设 |

| `Ch1/FiniteHarmonicInnerKernelBound.lean` | `S7FirstVarL1.lean`、`S8Gamma85.lean` | 原署名下属1的 `s7g_r1_pt` 与 `s8r_inner` 的精确 Jacobian 代数／像域换元证明适配为几乎处处形式；由实际归一化解方程与既有 QC 接口证明所需不等式，在同一有限复化族上保留 `(1-k²)⁻² J π/d²` 界；零集可依赖参数，未引入 C¹／D4／全局调和 L² 或统一外积分假设 |

| `Ch1/FiniteHarmonicSolutionInverse.lean` | `WRegFoundation.lean` | 原 Part C（署名下属5）的 `wr_invFun_eq`、`wr_ns2_inv_cont` 适配为同一有限复化族，复用已证联合连续性并直接调用现有 LiZhongQC `b34_b_inv_tendsto`；紧参数球及紧反射空间集的像在联合逆像开集中获得统一正极点间距，无空间导数正则性假设 |

| `Ch1/FiniteHarmonicCompactKernelBound.lean` | `S8Gamma85.lean` | 原署名下属1的 `s8g_c_L1` 的有界权重／乘积积分装配保留；由实际紧域极点间距与局部 QC 能量界替代原全局 D4 估计，内积分仍为整个上半平面；本项目 `ClosedSurfaceFiniteHarmonicKernelBound` 从同一原闭曲面覆盖导出所需真紧基本域，不假设复化参数自守性、gGamma 表示式或空间导数参数正则性 |

| `Ch1/QCSetIntegral.lean` | `QCVariationPlane.lean` | 原署名下属5的 `qcv_lintegral_image_eq` 的满测度可微集与 QC 零集像证明适配为任意可测子集上的实际复 Bochner 换元；调用当前 Mathlib Jacobian 积分公式，不附加逐点 C¹、积分收敛或密度界假设 |
| `Geometry/Teichmuller/NativeWeilPeterssonCompactKernel.lean` | `S8Gamma85.lean` | 原署名下属1的 `s8g_c_line2U` 核积分公式通过本项目既有实际调和投影自伴性、真实方向 Jacobian 抵消和新的 QC 子集换元装配；原 gGamma 的所选域不改写，原闭覆盖导出一个对全部实际系数与方向有效的真紧基本域；不假设 hC／D4／逐点空间可微或全局调和 L² |
| `Geometry/Teichmuller/NativeFiniteHarmonicNormalization.lean` | `S7Cor79.lean`、`Eq124General.lean` | 原 `s7g_c79_sig` 的有限上下半平面复化及 `e124_wU_eq_fMuSym` 的实际归一化约定，通过既有完整证明与本项目原调和基的 L∞ 几乎处处代表装配；实参数对角线上证明原 native normalizedMap 与同一 finiteHarmonicComplexCoefficient 的 normalizedSolution 完全相同，不增加逐点代表、空间导数或参数正则性假设 |
| `Geometry/Teichmuller/NativeWeilPeterssonFiniteCompactKernel.lean` | `S8Gamma85.lean`、`S7Cor79.lean` | 原署名下属1的 `s8g_c_line2U`／`s8g_c_L1` 及有限复化约定的实际消费者：在同一原闭覆盖导出的一个真紧基本域上，连接原有限 Bers 局部系数的实对角核恒等式与已证复参数球统一范数积分界；保留原度量的显式 smoothing 前提，不增加 hC／D4／空间导数正则性或独立复参数自守性假设 |
| `Ch1/CompactBeltramiOperators.lean` | `WRegFoundation.lean` | 原署名下属1（`[W1]`）的完整光滑紧支系数算子与 Neumann 迭代证明，保留 35 个原 `wr_*` 声明名和所有阶 0–3 的真实 Lp 估计；仅导入已接受 LiZhongQC `S11_IntegralOperators`，供实际有限复化族的局部空间正则性链使用，不向原 WP 目标添加光滑性前提 |
| `Ch1/CompactBeltramiSeries.lean` | `WRegFoundation.lean`、`S1_5_Variational.lean` | 保留源 `[W1]`／`[W2]`／`[W3]`／`[W4]` 标记及下属3的归一化级数署名，完整移入参数化 Neumann 项、C³ 级数收敛、同一 normalizedSolution 的级数识别及实际方向导数界；复用已接受 S11／S13、实际 normalizedSolution 所属 S21 和第一依赖模块，仅适配公开导入及废弃条件／有限和积分名称，未引入 Jacobian 正性或全局密度估计块 |
| `Ch1/SmoothCompactBeltramiFamily.lean` | `WRegFoundation.lean` | 原署名下属1（`[W1]`）的 `wr_lin_bounds`、`wr_all_levels`、`wr_D_zero_on`、`wr_affine_iter_cont`、`wr_lin_sc`、`wr_A3_local`、`wr_smooth_family` 七条完整原证明；通过已验证算子／级数层导出真实归一化紧支系数族的空间 C³ 和至三阶导数的参数联合连续性，仅调整模块边界，供同一有限 σ 的局部截断分解使用，不向最终 WP 目标添加光滑或密度前提 |
| `Ch1/LocalBeltramiFactorization.lean` | `WRegFoundation.lean`、`GroupInverseLimit.lean` | 保留源 `[W1]`／下属1、`[W4]`／下属4、`[W5]`／下属5署名及 26 条原声明名和完整证明：实际归一化族及逆的联合连续性、紧截断局部 Cauchy 分解、参数圆积分与真实空间至三阶导数连续性；仅移入既定局部依赖闭包和 `kn6_inverse_locallyUniform`，复用已接受 S34／QCVariationPlane 与紧族层，调整模块边界、废弃有限和连续性名称及无用局部变量名；不移入全局 Jacobian 正性或一般模型空间块 |

| `Ch1/LocalBeltramiSpatialHolomorphy.lean` | `WRegFoundation.lean`、`L613.lean`、`S7Cor79.lean` | 保留源 `[W1]`／`[W2]`／`[W4]` 标记、L613 的下属5及 S7Cor79 的下属1署名，完整移入双圆 Cauchy、混合导数装配、Wirtinger 交换与 `s7g_c79_slice` 共 13 条原证明；有限适配直接由原调和基证明实际 σ 在非实点光滑，并在 `‖P₁ e+P₂ Q₀‖ΣC<1` 的明确开域得到同一 normalizedSolution 与 dz 的联合连续性和第一参数全纯性，方向任意，无新正则／全局 Jacobian／密度前提 |
| `Ch1/FiniteHarmonicKernelAnalytic.lean` | `S7SecondVarGeneric.lean`、`QCVariationPlane.lean`、`S7Cor79.lean` | 保留原下属1的 `s7g_f2_Gint`／`s7g_f2_cauchy`／`s7g_f2_param` 与下属5的 `qcv_line_diff`／`qcv_gateaux_to_frechet` 五条完整证明；有限消费者按 `s7g_c79_dir` 的核装配，在同一给定紧外域 F 和整个上半平面上直接使用已证有限 σ 空间切片与真实统一范数积分界，导出逐参数可积性、Fubini 对原迭代积分的识别及全部有限复参数联合解析性，不增加 hC／D4／全局调和 L²／参数正则性假设 |

本地仅保留实际需要的声明与完整证明，导入改用本项目已有的 LiZhongQC 和 Mathlib 接口，采用项目的 `module`／`public import` 形式，并修正当前工具链产生的过时策略名称和无效策略警告。不移入上游参考书材料，也不把原作者的证明重新署名为本项目原创。

`Geometry/Quasiconformal/ConformalCauchyKernelCancellation.lean` 另适配同一上游提交 `TakhtajanTeo/Ch2/S2_Grunsky.lean` 中 `univalent_dslope_ne_zero` 的非消失证明，保留 Apache-2.0 归属。原 Cauchy 交换子命题的局部控制、可积控制函数和积分微分装配由本项目给出。
