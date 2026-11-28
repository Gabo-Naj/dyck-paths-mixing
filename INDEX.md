# Label-by-label index

Every `\label` of the paper's source and the Lean declaration that certifies it. Names are in the namespace `DyckCert`.

**Status.**

- **Exact** (48): the paper's statement, up to notation.
- **Exact, assumes CGM** (14): exact, with the Cryan–Guo–Mousa contraction as its only hypothesis, as in the paper (an implicit `n ≥ 1` is given in the note).
- **Equivalent** (14): the same statement with a hypothesis the paper leaves implicit (usually `n ≥ 1`) or an equivalent reformulation, given in the note.
- **Stronger** (1): implies the paper's statement.
- **Definition** (8): a definition, not a claim.
- **Weaker or missing:** none. Not formalized: the numerical evidence (`gap(L_n) = n` for `n ≤ 19`) and the conjecture, which the paper does not claim.

Every theorem listed takes only the hypotheses of the paper's statement (and CGM where marked); intermediate results such as the deletion inequality are already discharged.

Conventions throughout: positions are 0-indexed, and quadratic forms are unnormalised (the factor `1/C_n` cancels in every Rayleigh quotient).

| Label | Status | Lean | File |
|---|---|---|---|
| `eq:PL` | Equivalent | `Laplacian.eq_PL`, `Laplacian.eq_PL_matrix` <br>States `n ≥ 1` (for `n = 0` there are no pairs). | [Setup/Laplacian.lean](Dyckcert/Setup/Laplacian.lean) |
| `thm:main` | Exact, assumes CGM | `Paper.thm_main_upper`, `Paper.thm_main_lower`, `Paper.thm_main_upper_all_eps`, `Paper.thm_main_lower_all_eps` <br>`t_mix` unfolded. Only the upper bounds take CGM. | [Main.lean](Dyckcert/Main.lean) |
| `thm:gapintro` | Exact | `Paper.thm_gap`, `Paper.thm_gap_n3`, `Paper.thm_gap_relaxation` <br>Relaxation time: `2n−1 ≤ t_rel ≤ 3(2n−1)` for `n ≥ 2`. | [Main.lean](Dyckcert/Main.lean) |
| `eq:HD` | Definition | `ent`, `diss` <br>`D_n` is defined by its edge form; `eq:edgeform` proves the identity. | [Setup/Toolkit.lean](Dyckcert/Setup/Toolkit.lean) |
| `eq:edgeform` | Exact | `Laplacian.eq_edgeform` <br>Holds for every `f`, not only `f > 0`. | [Setup/Laplacian.lean](Dyckcert/Setup/Laplacian.lean) |
| `lem:drift` | Exact | `drift`, `drift_height` | [LowerBound/Drift.lean](Dyckcert/LowerBound/Drift.lean)<br>[Setup/Toolkit.lean](Dyckcert/Setup/Toolkit.lean) |
| `lem:azuma` | Exact | `drift_concentration`, `concentration_height` <br>The start `UⁿDⁿ` is given as `midHeight x₀ = n`, which is equivalent. | [LowerBound/Concentration.lean](Dyckcert/LowerBound/Concentration.lean)<br>[Setup/Toolkit.lean](Dyckcert/Setup/Toolkit.lean) |
| `lem:statheight` | Exact | `stationary_midHeight_tail_exact`, `stationary_height_tail_exact` | [LowerBound/StatHeightExact.lean](Dyckcert/LowerBound/StatHeightExact.lean) |
| `prop:lower` | Exact | `Paper.prop_lower`, `Paper.thm_main_lower_all_eps` <br>The "consequently" clause is `thm_main_lower_all_eps` (`t_mix` unfolded). | [Main.lean](Dyckcert/Main.lean) |
| `eq:catalan` | Exact | `Cliques.catalan_bound`, `Cliques.isDyck_of_catalan` <br>Both directions; indexed by up-step position (0-indexed) rather than by `j`. | [CompletionCliques/Cliques.lean](Dyckcert/CompletionCliques/Cliques.lean) |
| `eq:clique` | Definition | `Cliques.clique`, `Cliques.cdeg` | [CompletionCliques/Cliques.lean](Dyckcert/CompletionCliques/Cliques.lean) |
| `eq:cliqueform` | Equivalent | `Cliques.sum_facet_psi` <br>Ordered-pair form; states `n ≥ 1`. | [TowardsUpperBound/OrderedDegree.lean](Dyckcert/TowardsUpperBound/OrderedDegree.lean) |
| `lem:clique` | Equivalent | `EntropyLemmas.clique_dissipation_general`, `Cliques.facet_budget` <br>The budget part states `n ≥ 1`. | [CompletionCliques/EntropyLemmas.lean](Dyckcert/CompletionCliques/EntropyLemmas.lean)<br>[TowardsUpperBound/OrderedDegree.lean](Dyckcert/TowardsUpperBound/OrderedDegree.lean) |
| `eq:cliquediss` | Exact | `EntropyLemmas.clique_dissipation_general` <br>For any finite set. | [CompletionCliques/EntropyLemmas.lean](Dyckcert/CompletionCliques/EntropyLemmas.lean) |
| `eq:budget` | Equivalent | `Cliques.facet_budget` <br>Multiplied by `M`; states `n ≥ 1`. | [TowardsUpperBound/OrderedDegree.lean](Dyckcert/TowardsUpperBound/OrderedDegree.lean) |
| `lem:subset` | Exact | `EntropyLemmas.entU_subset` | [CompletionCliques/EntropyLemmas.lean](Dyckcert/CompletionCliques/EntropyLemmas.lean) |
| `eq:subset` | Exact | `EntropyLemmas.entU_subset` | [CompletionCliques/EntropyLemmas.lean](Dyckcert/CompletionCliques/EntropyLemmas.lean) |
| `lem:ordered` | Exact | `Cliques.ordered_degree` <br>Indexed by the up-step position rather than by `j`. | [TowardsUpperBound/OrderedDegree.lean](Dyckcert/TowardsUpperBound/OrderedDegree.lean) |
| `eq:ordered` | Exact | `Cliques.ordered_degree` | [TowardsUpperBound/OrderedDegree.lean](Dyckcert/TowardsUpperBound/OrderedDegree.lean) |
| `eq:hclosed` | Exact | `Cliques.height_before_up` <br>0-indexed. | [TowardsUpperBound/OrderedDegree.lean](Dyckcert/TowardsUpperBound/OrderedDegree.lean) |
| `eq:residual` | Exact | `entCond`, `UpperAssembly.entCond_eq_sub` <br>Chain rule for any key. | [Setup/Toolkit.lean](Dyckcert/Setup/Toolkit.lean)<br>[UpperBound/UpperAssembly.lean](Dyckcert/UpperBound/UpperAssembly.lean) |
| `eq:cgm` | Exact, assumes CGM | `OneSided.CGMContraction` <br>The one assumption, for every matroid; stated multiplied by `|ℬ|`, with the expectation over a uniform basis and a uniform deleted element written out. | [TowardsUpperBound/OneSided.lean](Dyckcert/TowardsUpperBound/OneSided.lean) |
| `prop:oneside` | Exact, assumes CGM | `OneSided.cgmFactorization_of_abstract`, `OneSided.oneSided_of_cgm` <br>No normalisation `E f = 1` needed. | [TowardsUpperBound/OneSided.lean](Dyckcert/TowardsUpperBound/OneSided.lean) |
| `eq:oneside` | Exact, assumes CGM | `OneSided.cgmFactorization_of_abstract`, `OneSided.oneSided_of_cgm` | [TowardsUpperBound/OneSided.lean](Dyckcert/TowardsUpperBound/OneSided.lean) |
| `eq:atomineq` | Exact, assumes CGM | `PaperSteps.atom_presum`, `OneSided.atom_cgm` <br>Multiplied by `|A|`. | [TowardsUpperBound/OneSided.lean](Dyckcert/TowardsUpperBound/OneSided.lean)<br>[UpperBound/Steps.lean](Dyckcert/UpperBound/Steps.lean) |
| `eq:presum` | Exact, assumes CGM | `PaperSteps.presum` <br>States `n ≥ 1`. | [UpperBound/Steps.lean](Dyckcert/UpperBound/Steps.lean) |
| `eq:reindexed` | Exact, assumes CGM | `OneSided.level_bound` <br>Multiplied by `M`; states `n ≥ 1` (implied by `s < n`). | [TowardsUpperBound/OneSided.lean](Dyckcert/TowardsUpperBound/OneSided.lean) |
| `eq:dsquared` | Equivalent | `OneSided.facet_levels` <br>States `n ≥ 1`. | [TowardsUpperBound/OneSided.lean](Dyckcert/TowardsUpperBound/OneSided.lean) |
| `eq:onesideD` | Exact, assumes CGM | `PaperSteps.onesideD` | [UpperBound/FromCGM.lean](Dyckcert/UpperBound/FromCGM.lean) |
| `eq:m` | Definition | `m = n / 8` (floor), with the standing hypothesis `16 ≤ n`. | — |
| `eq:twosided` | Exact, assumes CGM | `PaperSteps.twosided` | [UpperBound/Steps.lean](Dyckcert/UpperBound/Steps.lean) |
| `eq:HXY` | Definition | `condAvg`, `prefixKey`, `suffixKey` | [Setup/Toolkit.lean](Dyckcert/Setup/Toolkit.lean) |
| `eq:RHrel` | Exact | `UpperAssembly.entCond_eq_sub` | [UpperBound/UpperAssembly.lean](Dyckcert/UpperBound/UpperAssembly.lean) |
| `eq:goal` | Exact | `twoEnded_entropy_bound` <br>`C = 25/2`. | [TowardsUpperBound/Marginals.lean](Dyckcert/TowardsUpperBound/Marginals.lean) |
| `eq:qN` | Exact | `PaperSteps.qN_bound` <br>`N ≥ 3n/4` as `3n ≤ 4(n − 2⌊n/8⌋)`; `q` and `N` are written inline as `n − m` and `n − 2m`. | [UpperBound/FromCGM.lean](Dyckcert/UpperBound/FromCGM.lean) |
| `lem:counts` | Exact | `Bridge.ballot_closed`, `Bridge.bridge_reflection`, `Marginals.keyCard_prefixKey`, `Marginals.keyCard_suffixKey`, `Marginals.keyCard_joint` <br>Ballot with denominator cleared, bridge in additive form, marginals as counts. | [TowardsUpperBound/Bridge.lean](Dyckcert/TowardsUpperBound/Bridge.lean)<br>[TowardsUpperBound/Marginals.lean](Dyckcert/TowardsUpperBound/Marginals.lean) |
| `eq:ballot` | Exact | `Bridge.ballot_closed` <br>Denominator cleared. | [TowardsUpperBound/Bridge.lean](Dyckcert/TowardsUpperBound/Bridge.lean) |
| `eq:bridgecount` | Exact | `Bridge.bridge_reflection` <br>Additive form (no truncated subtraction). | [TowardsUpperBound/Bridge.lean](Dyckcert/TowardsUpperBound/Bridge.lean) |
| `eq:marginals` | Exact | `Marginals.keyCard_prefixKey`, `Marginals.keyCard_suffixKey`, `Marginals.keyCard_joint` <br>As counts. | [TowardsUpperBound/Marginals.lean](Dyckcert/TowardsUpperBound/Marginals.lean) |
| `eq:Rdef` | Definition | `Correlation.Rratio`, `TwoEnded.logCorr` | [TowardsUpperBound/Correlation.lean](Dyckcert/TowardsUpperBound/Correlation.lean)<br>[TowardsUpperBound/TwoEnded.lean](Dyckcert/TowardsUpperBound/TwoEnded.lean) |
| `eq:pibarcomp` | Exact | `Correlation.piX_mul_eq`, `Correlation.barPiX_le_piX`, `Correlation.piXY_le` <br>Denominator cleared. | [TowardsUpperBound/Correlation.lean](Dyckcert/TowardsUpperBound/Correlation.lean) |
| `eq:RtobarR` | Exact | `Correlation.Rratio_le` | [TowardsUpperBound/Correlation.lean](Dyckcert/TowardsUpperBound/Correlation.lean) |
| `lem:corr` | Exact | `Correlation.corrbound` <br>`C = log 3`, under `N ≥ 3n/4`. | [TowardsUpperBound/CorrExact.lean](Dyckcert/TowardsUpperBound/CorrExact.lean) |
| `eq:corrbound` | Exact | `Correlation.corrbound` | [TowardsUpperBound/CorrExact.lean](Dyckcert/TowardsUpperBound/CorrExact.lean) |
| `eq:Rfinal` | Exact | `Correlation.log_Rratio_le`, `Marginals.logCorr_le` <br>`C = 3`. | [TowardsUpperBound/Correlation.lean](Dyckcert/TowardsUpperBound/Correlation.lean)<br>[TowardsUpperBound/Marginals.lean](Dyckcert/TowardsUpperBound/Marginals.lean) |
| `lem:height` | Exact | `TwoEnded.log_bdyExpMoment_le`, `Marginals.avgOn_exp_bdyHeight_rc` <br>`C = 8`. | [TowardsUpperBound/Marginals.lean](Dyckcert/TowardsUpperBound/Marginals.lean)<br>[TowardsUpperBound/TwoEnded.lean](Dyckcert/TowardsUpperBound/TwoEnded.lean) |
| `eq:expmom` | Exact | `TwoEnded.log_bdyExpMoment_le` | [TowardsUpperBound/TwoEnded.lean](Dyckcert/TowardsUpperBound/TwoEnded.lean) |
| `lem:twoended` | Exact | `twoEnded_entropy_bound` | [TowardsUpperBound/Marginals.lean](Dyckcert/TowardsUpperBound/Marginals.lean) |
| `eq:twoended` | Exact | `twoEnded_entropy_bound` | [TowardsUpperBound/Marginals.lean](Dyckcert/TowardsUpperBound/Marginals.lean) |
| `eq:assembly` | Exact | `TwoEnded.twoEnded_assembly`, `TwoEnded.ent_condAvg_le` | [TowardsUpperBound/TwoEnded.lean](Dyckcert/TowardsUpperBound/TwoEnded.lean) |
| `eq:DV` | Exact | `PaperSteps.dv_bound` | [UpperBound/Steps.lean](Dyckcert/UpperBound/Steps.lean) |
| `eq:Rlower` | Exact | `PaperSteps.Rlower` | [UpperBound/Steps.lean](Dyckcert/UpperBound/Steps.lean) |
| `prop:mlsi` | Exact, assumes CGM | `PaperSteps.prop_mlsi` | [UpperBound/FromCGM.lean](Dyckcert/UpperBound/FromCGM.lean) |
| `eq:mlsi` | Exact, assumes CGM | `PaperSteps.defective_mlsi` <br>`c = 1/32`. | [UpperBound/FromCGM.lean](Dyckcert/UpperBound/FromCGM.lean) |
| `eq:mlsiclean` | Exact, assumes CGM | `PaperSteps.mlsi_clean` | [UpperBound/FromCGM.lean](Dyckcert/UpperBound/FromCGM.lean) |
| `eq:dissipation` | Equivalent | `PointMass.hasDerivAt_ent_contDens_of_prob` <br>States `n ≥ 1`. | [UpperBound/PointMass/Entropy.lean](Dyckcert/UpperBound/PointMass/Entropy.lean) |
| `eq:H0` | Exact | `PointMass.ent_delta_le` | [UpperBound/PointMass/InitialEntropy.lean](Dyckcert/UpperBound/PointMass/InitialEntropy.lean) |
| `eq:T1` | Exact, assumes CGM | `PaperSteps.T1_of_CGM` <br>States `n ≥ 1`. | [UpperBound/Steps.lean](Dyckcert/UpperBound/Steps.lean) |
| `eq:K` | Equivalent | `WarmStart.Klevel`, `WarmStart.warmStart_poly` <br>States `n ≥ 2` and `H(f) ≤ A log(en)` (the paper's `f = f_{T_1}`). | [UpperBound/WarmStart/Truncation.lean](Dyckcert/UpperBound/WarmStart/Truncation.lean) |
| `eq:chi2` | Equivalent | `WarmStart.chiSq_le_supNorm`, `WarmStart.warmStart_K_chi2` <br>Same hypotheses as `eq:K`. | [UpperBound/WarmStart/Truncation.lean](Dyckcert/UpperBound/WarmStart/Truncation.lean) |
| `eq:lambdan` | Equivalent | `WarmStart.lambdaN_ge` <br>States `n ≥ 2`. | [UpperBound/WarmStart/Contraction.lean](Dyckcert/UpperBound/WarmStart/Contraction.lean) |
| `eq:cont` | Exact, assumes CGM | `WarmStart.tContMix_sixteenth_of_CGM` | [UpperBound/WarmStart/ContMixing.lean](Dyckcert/UpperBound/WarmStart/ContMixing.lean) |
| `eq:lazy` | Equivalent | `one_sub_P_self_le`, `lazy_lt_half` <br>States `n ≥ 1`. | [UpperBound/UpperInternal.lean](Dyckcert/UpperBound/UpperInternal.lean) |
| `rem:exactgap` | Equivalent | `Paper.remark_gap_identity`, `Paper.remark_conjecture_iff`, `Paper.remark_heatbath` <br>States `n ≥ 2`. The numerics and the conjecture are not formalized. | [Main.lean](Dyckcert/Main.lean) |
| `prop:gapupper` | Exact | `Paper.prop_gapupper`, `gap_upper_exact` | [Main.lean](Dyckcert/Main.lean)<br>[SpectralGap/GapUpperExact.lean](Dyckcert/SpectralGap/GapUpperExact.lean) |
| `thm:n12 (unlabelled)` | Exact | `Paper.thm_gap_n12`, `gap_upper_exact` | [Main.lean](Dyckcert/Main.lean)<br>[SpectralGap/GapUpperExact.lean](Dyckcert/SpectralGap/GapUpperExact.lean) |
| `eq:deletion` | Exact | `MatroidPoincare.matroidPoincare` <br>For every matroid. | [SpectralGap/MatroidPoincare.lean](Dyckcert/SpectralGap/MatroidPoincare.lean) |
| `eq:cliques` | Equivalent | `GapTwelve.dirich_eq_cliques` <br>States `n ≥ 1`. | [SpectralGap/GapTwelve/Var.lean](Dyckcert/SpectralGap/GapTwelve/Var.lean) |
| `eq:ends` | Stronger | `GapTwelve.reveal_ends` <br>Each end separately, for any `m ≤ n`; states `n ≥ 1`. | [SpectralGap/FromDeletion.lean](Dyckcert/SpectralGap/FromDeletion.lean) |
| `eq:height-cov` | Exact | `GapTwelve.height_cov_quarter` | [SpectralGap/GapTwelve/HeightCov.lean](Dyckcert/SpectralGap/GapTwelve/HeightCov.lean) |
| `eq:sectors` | Exact | `SectorDec.sectors_decomposition` | [SpectralGap/SectorDecomposition.lean](Dyckcert/SpectralGap/SectorDecomposition.lean) |
| `lem:sectors` | Exact | `SectorDec.lem_sectors`, `oddSector_bound` | [SpectralGap/OddSector.lean](Dyckcert/SpectralGap/OddSector.lean)<br>[SpectralGap/SectorBound.lean](Dyckcert/SpectralGap/SectorBound.lean) |
| `eq:EhL` | Definition | `MotzkinState`, `IsMotzkin` | [SpectralGap/Motzkin.lean](Dyckcert/SpectralGap/Motzkin.lean) |
| `eq:weights` | Definition | `mWeight` | [SpectralGap/Motzkin.lean](Dyckcert/SpectralGap/Motzkin.lean) |
| `eq:native` | Definition | `nativeForm` | [SpectralGap/Motzkin.lean](Dyckcert/SpectralGap/Motzkin.lean) |
| `eq:quotient` | Equivalent | `QuotientBundle.eq_quotient`, `QuotientBundle.quotientEquiv` <br>States `n ≥ 1`. | [SpectralGap/QuotientBundle.lean](Dyckcert/SpectralGap/QuotientBundle.lean) |
| `lem:allcutframe` | Exact | `allCutFrame` | [SpectralGap/AllCutFrame.lean](Dyckcert/SpectralGap/AllCutFrame.lean) |
| `eq:allcutframe` | Exact | `allCutFrame` | [SpectralGap/AllCutFrame.lean](Dyckcert/SpectralGap/AllCutFrame.lean) |
| `eq:allcutcorr` | Exact | `ACF.corrNorms_isGreatest` | [SpectralGap/AllCutFrame/CorrExact.lean](Dyckcert/SpectralGap/AllCutFrame/CorrExact.lean) |
| `eq:allcutDU` | Exact | `AllCut.allcutDU` | [SpectralGap/FromDeletion.lean](Dyckcert/SpectralGap/FromDeletion.lean) |
| `lem:allcutbudget` | Exact | `AllCut.allcutbudget` | [SpectralGap/FromDeletion.lean](Dyckcert/SpectralGap/FromDeletion.lean) |
| `eq:allcutbudget` | Exact | `AllCut.allcutbudget` | [SpectralGap/FromDeletion.lean](Dyckcert/SpectralGap/FromDeletion.lean) |
| `eq:allcutcontrasts` | Equivalent | `AllCut.eq_allcutcontrasts`, `AllCut.sum_fibre_forms` <br>States `n ≥ 1`; the `a_j` are 1-indexed. | [SpectralGap/AllCut/ContrastsPerFibre.lean](Dyckcert/SpectralGap/AllCut/ContrastsPerFibre.lean) |
| `lem:allcutclone` | Exact | `AllCut.allcutclone_paper` | [SpectralGap/AllCut/AdditionFibres.lean](Dyckcert/SpectralGap/AllCut/AdditionFibres.lean) |
| `lem:heatbath` | Exact | `nativeForm_ge_heatBath` | [SpectralGap/Motzkin.lean](Dyckcert/SpectralGap/Motzkin.lean) |

## Claims in the text without a label

| Claim | Lean | File |
|---|---|---|
| §1: the chain is symmetric, hence reversible | `P_symm` | [Setup/Stationary.lean](Dyckcert/Setup/Stationary.lean) |
| §1: the uniform measure is stationary | `Paper.stationary` | [Main.lean](Dyckcert/Main.lean) |
| §1: the entropy of a point mass is `log C_n`, of order `n` | `PointMass.log_catalan_order_n` | [UpperBound/PointMass/CatalanOrder.lean](Dyckcert/UpperBound/PointMass/CatalanOrder.lean) |
| `sec:bothends`: `s ↦ R^U_s(f)` is nonincreasing | `UpperAssembly.entCond_mono` | [UpperBound/UpperAssembly.lean](Dyckcert/UpperBound/UpperAssembly.lean) |
| `sec:mixing`: the legal-swap graph is connected, so `f_t > 0` for `t > 0` | `PointMass.legalGraph_connected`, `PointMass.contDens_pos_of_prob` | [UpperBound/PointMass/Connectivity.lean](Dyckcert/UpperBound/PointMass/Connectivity.lean)<br>[UpperBound/PointMass/Positivity.lean](Dyckcert/UpperBound/PointMass/Positivity.lean) |
| `sec:mixing`: the dissipation identity, integrated down to `t = 0` | `PointMass.continuous_ent_contDens_delta`, `PointMass.ent_sub_ent_eq_integral_delta` | [UpperBound/PointMass/Entropy.lean](Dyckcert/UpperBound/PointMass/Entropy.lean) |
| `sec:mixing`: the `L²` contraction at rate `λ_n` | `SectionTwelve.chiSq_contraction` | [UpperBound/SectionTwelve.lean](Dyckcert/UpperBound/SectionTwelve.lean) |
| `sec:disc`: `Q_n = 2P_n − I` is stochastic, `P_n = (I+Q_n)/2`, `e^{t(P_n−I)} = e^{(t/2)(Q_n−I)}` | `LPW.F1.QR_nonneg`, `LPW.F1.QR_rowsum`, `LPW.F1.lazy_QR`, `LPW.F1.exp_QR` | [UpperBound/LPW.lean](Dyckcert/UpperBound/LPW.lean) |
| `sec:disc`: from continuous to discrete time. The paper cites LP Theorem 20.3(ii) and Lemma 20.4; Theorem 20.3(ii) is proved for any finite chain, and Lemma 20.4 in the form `η_m ≤ 1/8` for large `m`, which is all the argument uses | `lazyContinuousComparison`, `LPW.thm20_3_ii`, `LPW.etaSmall` | [Core.lean](Dyckcert/Core.lean)<br>[UpperBound/LPW/Thm20_3.lean](Dyckcert/UpperBound/LPW/Thm20_3.lean)<br>[UpperBound/LPWEta.lean](Dyckcert/UpperBound/LPWEta.lean) |
| `sec:disc`: `d(t+s) ≤ 2d(t)d(s)` | `tvDist_dist_add_le` | [UpperBound/AllEps.lean](Dyckcert/UpperBound/AllEps.lean) |

**Headings and figures** (no claim of their own beyond those indexed above; the caption of `fig:lower` restates `lem:drift` and `lem:statheight`, and that of `fig:twoends` restates `eq:Rfinal` and `lem:height`): `sec:intro`, `sec:lower`, `fig:lower`, `sec:cliques`, `sec:ordered`, `fig:ordered`, `sec:oneside`, `sec:bothends`, `fig:twoends`, `sec:bridge`, `sec:corr`, `sec:height`, `sec:mlsi`, `sec:mixing`, `sec:disc`, `sec:concl`, `app:gap`, `sec:matroid`, `app:sectors`, `fig:motzkin`, `app:allcut`, `app:heatbath`.
