# Historical Lean steps · Lean 4.22.0-rc3

This directory preserves the five public modules and their 23 checked steps from [Atlas](https://github.com/CU-CM3/NonlocalAtlasDemo/tree/174311e5f6b8b1e72c0708ecbcfe277132cdb282/lean). They are independent of the [current Lean package](../lean/) and grant no additional full-proof status. Run the checks from this directory with the pinned toolchain and Mathlib revision.

~~~sh
lake exe cache get
lake build
lake env node check.mjs
~~~

这五个旧模块对应 23 条有版本的 Theorem。每个 `-- claim:` 标记下有一条可以检查的引理，附有明确的假设。旧模块只支持这些步骤。新版 [NonLocalLib](../lean/README.md) 对相同结论另行登记完整证明和版本核对记录。网页只依据经过该项核对的主定理显示完整验证。

| 论文及版本 | 已写进 Lean 的内容 | 仍需建立 |
| --- | --- | --- |
| [C2 · 非局部向量微积分](Nonlocal/C2.lean) · [2011 作者稿](https://ora.ox.ac.uk/objects/uuid%3A5d9607c1-46cb-48a5-b448-e3079cd04fec/files/mece8c9c0317b56e1cb9f4763c3c8344b) | 3.1、4.1。点积、数乘、叉积的转置，反对称核换元与内外交互通量 | 算子定义域、核支撑和可积性 |
| [N2 · 渐近相容离散](Nonlocal/N2.lean) · [2014 正式版](https://archive.ymsc.tsinghua.edu.cn/pacm_download/192/8699-td14sinum.pdf) | 2.5、2.6、2.7、2.9、3.8、3.11、3.12、3.13、4.5。Céa 估计、紧性与不同趋限路径 | 参数空间、插值及奇异核估计。3.12 目前只覆盖加强条件的情形 |
| [S02 · Allen–Cahn 谱法](Nonlocal/S02.lean) · [2016 正式版](https://www.columbia.edu/~qd2125/Res/dy16sinum.pdf) | 4、5。质量界、误差平方的积分因子与二阶率 | 从 Fourier 系统推出能量、正则性和对 N 一致的累积误差界 |
| [N3 · Neumann 约束](Nonlocal/N3.lean) · [2017 正式版](https://www.columbia.edu/~qd2125/Res/ttd17amc.pdf) | 3.3、3.5、3.10、3.11。逆算子界、弱极限唯一性、屏障比较与左端一阶矩修正 | 零均值空间上的一致 Poincaré 界。混合边界情形另需右侧光滑零延拓、比较原理和残差估计 |
| [S12 · Navier 配点](Nonlocal/S12.lean) · [2020 年 v2](https://arxiv.org/pdf/2001.00649v2) | 2.1、4.1、4.8、4.10、5.1、5.6。能量下界、重构误差、方向符号与两类趋限 | 具体 RK 稳定性、频域统一下界和求积矩。5.6 固定 δ = Mh，4.10 无此限制 |

## From historical steps to reviewed theorems

Match by the complete result ID, including its version. The middle columns link to two separately checked declarations. The last column describes the current theorem. Ten cover the selected paper statement and thirteen cover an explicit revision. Read the assumptions and correspondence in [the edition reviews](../lean/editions.json) before using a result.

从下表的同一行可以打开旧引理和现行主定理。现行证明单独核验。标有 Revised 的 13 项覆盖修订陈述，引用时请保留版本号和修订条件。

| Versioned result | Lean 4.22.0-rc3 step | Lean 4.37.1 theorem in `NonLocalLib.Application` | Statement |
| --- | --- | --- | --- |
| `C2-T3.1@1` | [`adjointPairing`](Nonlocal/C2.lean#L89) | [`C2Complete.adjoint_identities`](../lean/NonLocalLib/Application/C2CompleteOperators.lean#L89-L115) | As stated |
| `C2-T4.1@1` | [`volumeFlux`](Nonlocal/C2.lean#L128) | [`C2Complete.integral_identities`](../lean/NonLocalLib/Application/C2CompleteOperators.lean#L118-L133) | As stated |
| `N2-theorem-2-5@2` | [`compactLimit`](Nonlocal/N2.lean#L32) | [`N2.Family.parameterLimit`](../lean/NonLocalLib/Application/N2Parameters.lean#L114-L126) | Revised |
| `N2-theorem-2-6@1` | [`cea`](Nonlocal/N2.lean#L67) | [`N2.meshLimit`](../lean/NonLocalLib/Application/N2Discretization.lean#L23-L56) | As stated |
| `N2-theorem-2-7@2` | [`fixedMesh`](Nonlocal/N2.lean#L124) | [`N2.Family.fixedLimit`](../lean/NonLocalLib/Application/N2Fixed.lean#L68-L93) | Revised |
| `N2-theorem-2-9@2` | [`jointLimit`](Nonlocal/N2.lean#L154) | [`N2.Family.jointPaths`](../lean/NonLocalLib/Application/N2Parameters.lean#L131-L147) | Revised |
| `N2-theorem-3-8@2` | [`continuousP1`](Nonlocal/N2.lean#L184) | [`N2.enrichedLimit`](../lean/NonLocalLib/Application/N2Enrichment.lean#L67-L95) | Revised |
| `N2-theorem-3-11@1` | [`energyOnFixedSpace`](Nonlocal/N2.lean#L213) | [`N2.conformingLimit`](../lean/NonLocalLib/Application/N2Conforming.lean#L68-L111) | As stated |
| `N2-theorem-3-12@2` | [`intersectionLimit`](Nonlocal/N2.lean#L228) | [`N2.fixedIntersection`](../lean/NonLocalLib/Application/N2Domain.lean#L98-L124) | Revised |
| `N2-theorem-3-13@2` | [`cellRatio`](Nonlocal/N2.lean#L248) | [`N2.cellsLimit`](../lean/NonLocalLib/Application/N2P0.lean#L56-L93) | Revised |
| `N2-theorem-4-5@2` | [`vectorP1`](Nonlocal/N2.lean#L275) | [`N2.Elastic.elasticLimit`](../lean/NonLocalLib/Application/N2ElasticLimit.lean#L31-L62) | Revised |
| `S02-theorem-4@2` | [`massBound`](Nonlocal/S02.lean#L47) | [`S02.Allen.regular_estimates`](../lean/NonLocalLib/Application/S02RegularData.lean#L49-L73) | Revised |
| `S02-theorem-5@1` | [`secondOrder`](Nonlocal/S02.lean#L70) | [`S02.Allen.allenLimit`](../lean/NonLocalLib/Application/S02AllenEnergy.lean#L131-L165) | As stated |
| `N3-t3-3@1` | [`inverseBound`](Nonlocal/N3.lean#L19) | [`N3.intervalInverse`](../lean/NonLocalLib/Application/N3.lean#L391-L403) | As stated |
| `N3-t3-5@1` | [`localLimit`](Nonlocal/N3.lean#L39) | [`N3.fixedLoadLimit`](../lean/NonLocalLib/Application/N3Horizon.lean#L55-L66) | As stated |
| `N3-t3-10@1` | [`barrierBound`](Nonlocal/N3.lean#L60) | [`N3.Mixed.mixed_smooth_limit`](../lean/NonLocalLib/Application/N3EnergyMixedLimits.lean#L44-L59) | As stated |
| `N3-t3-11@1` | [`fluxCancellation`](Nonlocal/N3.lean#L92) | [`N3.Mixed.flux_smooth_limit`](../lean/NonLocalLib/Application/N3EnergyMixedLimits.lean#L62-L79) | As stated |
| `S12-T2.1@1` | [`lameLowerBound`](Nonlocal/S12.lean#L17) | [`S12.Static.staticNavier`](../lean/NonLocalLib/Application/S12Coercivity.lean#L60-L84) | As stated |
| `S12-T4.1@2` | [`collocationStability`](Nonlocal/S12.lean#L29) | [`S12.Interpolation.continuous_stability`](../lean/NonLocalLib/Application/S12InterpolationStability.lean#L70-L88) | Revised |
| `S12-T4.8@2` | [`fixedHorizon`](Nonlocal/S12.lean#L55) | [`S12.Interpolation.nonlocal_rate`](../lean/NonLocalLib/Application/S12InterpolationRates.lean#L58-L87) | Revised |
| `S12-T4.10@2` | [`localRate`](Nonlocal/S12.lean#L67) | [`S12.Interpolation.local_limit_rate`](../lean/NonLocalLib/Application/S12InterpolationLocalRates.lean#L50-L78) | Revised |
| `S12-T5.1@2` | [`nonresonantSymbol`](Nonlocal/S12.lean#L83) | [`S12.Interpolation.finite_stability`](../lean/NonLocalLib/Application/S12InterpolationStability.lean#L91-L117) | Revised |
| `S12-T5.6@2` | [`quadratureRate`](Nonlocal/S12.lean#L98) | [`S12.Interpolation.finite_limit_rate`](../lean/NonLocalLib/Application/S12InterpolationLocalRates.lean#L81-L118) | Revised |

## 建议先看 N2 定理 2.6

在 [N2.lean](Nonlocal/N2.lean) 搜索 `theorem cea`。固定模型参数后，精确解和离散解在离散空间上有相同的载荷。两式相减，误差与离散检验函数正交。再以强制性和连续性夹住误差能量，得到常数 C₂/C₁ 乘最佳逼近误差的上界。最后由给定的逼近序列推出收敛。代码假设两种解已存在，且有合适的逼近序列。还需在原文的空间中证明这些前提。

历史工具链为 Lean 4.22.0-rc3，Mathlib 固定为 [68bc12ad](https://github.com/leanprover-community/mathlib4/tree/68bc12adcc1f725a42c969d4cd2d46af1c71f7c8)。[既有形式化工作](PRIOR_ART.md)和[四份扩展草稿](../archive/lean-experimental/README.md)可单独查阅。
