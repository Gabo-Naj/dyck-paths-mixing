import Dyckcert

/-! Prints the axioms of the main results of the paper (`Dyckcert/Main.lean`) and of every
theorem named in `INDEX.md`. Expected for each: `[propext, Classical.choice, Quot.sound]`.
The Cryan–Guo–Mousa contraction is an explicit hypothesis of the upper bounds, not an axiom;
its statement is printed at the end. -/

-- Main.lean
#print axioms DyckCert.Paper.thm_main_upper
#print axioms DyckCert.Paper.thm_main_lower
#print axioms DyckCert.Paper.thm_main_upper_all_eps
#print axioms DyckCert.Paper.thm_main_lower_all_eps
#print axioms DyckCert.Paper.stationary
#print axioms DyckCert.Paper.prop_lower
#print axioms DyckCert.Paper.thm_gap
#print axioms DyckCert.Paper.thm_gap_n3
#print axioms DyckCert.Paper.thm_gap_relaxation
#print axioms DyckCert.Paper.thm_gap_n12
#print axioms DyckCert.Paper.prop_gapupper
#print axioms DyckCert.Paper.remark_gap_identity
#print axioms DyckCert.Paper.remark_conjecture_iff
#print axioms DyckCert.Paper.remark_heatbath

-- INDEX.md
#print axioms DyckCert.Laplacian.eq_PL
#print axioms DyckCert.Laplacian.eq_PL_matrix
#print axioms DyckCert.Laplacian.eq_edgeform
#print axioms DyckCert.drift
#print axioms DyckCert.drift_height
#print axioms DyckCert.drift_concentration
#print axioms DyckCert.concentration_height
#print axioms DyckCert.stationary_midHeight_tail_exact
#print axioms DyckCert.stationary_height_tail_exact
#print axioms DyckCert.Cliques.catalan_bound
#print axioms DyckCert.Cliques.isDyck_of_catalan
#print axioms DyckCert.Cliques.sum_facet_psi
#print axioms DyckCert.EntropyLemmas.clique_dissipation_general
#print axioms DyckCert.Cliques.facet_budget
#print axioms DyckCert.EntropyLemmas.entU_subset
#print axioms DyckCert.Cliques.ordered_degree
#print axioms DyckCert.Cliques.height_before_up
#print axioms DyckCert.entCond
#print axioms DyckCert.UpperAssembly.entCond_eq_sub
#print axioms DyckCert.OneSided.cgmFactorization_of_abstract
#print axioms DyckCert.OneSided.oneSided_of_cgm
#print axioms DyckCert.PaperSteps.atom_presum
#print axioms DyckCert.OneSided.atom_cgm
#print axioms DyckCert.PaperSteps.presum
#print axioms DyckCert.OneSided.level_bound
#print axioms DyckCert.OneSided.facet_levels
#print axioms DyckCert.PaperSteps.onesideD
#print axioms DyckCert.PaperSteps.twosided
#print axioms DyckCert.twoEnded_entropy_bound
#print axioms DyckCert.PaperSteps.qN_bound
#print axioms DyckCert.Bridge.ballot_closed
#print axioms DyckCert.Bridge.bridge_reflection
#print axioms DyckCert.Marginals.keyCard_prefixKey
#print axioms DyckCert.Marginals.keyCard_suffixKey
#print axioms DyckCert.Marginals.keyCard_joint
#print axioms DyckCert.Correlation.piX_mul_eq
#print axioms DyckCert.Correlation.barPiX_le_piX
#print axioms DyckCert.Correlation.piXY_le
#print axioms DyckCert.Correlation.Rratio_le
#print axioms DyckCert.Correlation.corrbound
#print axioms DyckCert.Correlation.log_Rratio_le
#print axioms DyckCert.Marginals.logCorr_le
#print axioms DyckCert.TwoEnded.log_bdyExpMoment_le
#print axioms DyckCert.Marginals.avgOn_exp_bdyHeight_rc
#print axioms DyckCert.TwoEnded.twoEnded_assembly
#print axioms DyckCert.TwoEnded.ent_condAvg_le
#print axioms DyckCert.PaperSteps.dv_bound
#print axioms DyckCert.PaperSteps.Rlower
#print axioms DyckCert.PaperSteps.prop_mlsi
#print axioms DyckCert.PaperSteps.defective_mlsi
#print axioms DyckCert.PaperSteps.mlsi_clean
#print axioms DyckCert.PointMass.hasDerivAt_ent_contDens_of_prob
#print axioms DyckCert.PointMass.ent_delta_le
#print axioms DyckCert.PaperSteps.T1_of_CGM
#print axioms DyckCert.WarmStart.Klevel
#print axioms DyckCert.WarmStart.warmStart_poly
#print axioms DyckCert.WarmStart.chiSq_le_supNorm
#print axioms DyckCert.WarmStart.warmStart_K_chi2
#print axioms DyckCert.WarmStart.lambdaN_ge
#print axioms DyckCert.WarmStart.tContMix_sixteenth_of_CGM
#print axioms DyckCert.one_sub_P_self_le
#print axioms DyckCert.lazy_lt_half
#print axioms DyckCert.gap_upper_exact
#print axioms DyckCert.MatroidPoincare.matroidPoincare
#print axioms DyckCert.GapTwelve.dirich_eq_cliques
#print axioms DyckCert.GapTwelve.reveal_ends
#print axioms DyckCert.GapTwelve.height_cov_quarter
#print axioms DyckCert.SectorDec.sectors_decomposition
#print axioms DyckCert.SectorDec.lem_sectors
#print axioms DyckCert.oddSector_bound
#print axioms DyckCert.QuotientBundle.eq_quotient
#print axioms DyckCert.QuotientBundle.quotientEquiv
#print axioms DyckCert.allCutFrame
#print axioms DyckCert.ACF.corrNorms_isGreatest
#print axioms DyckCert.AllCut.allcutDU
#print axioms DyckCert.AllCut.allcutbudget
#print axioms DyckCert.AllCut.eq_allcutcontrasts
#print axioms DyckCert.AllCut.sum_fibre_forms
#print axioms DyckCert.AllCut.allcutclone_paper
#print axioms DyckCert.nativeForm_ge_heatBath
#print axioms DyckCert.P_symm
#print axioms DyckCert.PointMass.log_catalan_order_n
#print axioms DyckCert.UpperAssembly.entCond_mono
#print axioms DyckCert.PointMass.legalGraph_connected
#print axioms DyckCert.PointMass.contDens_pos_of_prob
#print axioms DyckCert.PointMass.continuous_ent_contDens_delta
#print axioms DyckCert.PointMass.ent_sub_ent_eq_integral_delta
#print axioms DyckCert.SectionTwelve.chiSq_contraction
#print axioms DyckCert.LPW.F1.QR_nonneg
#print axioms DyckCert.LPW.F1.QR_rowsum
#print axioms DyckCert.LPW.F1.lazy_QR
#print axioms DyckCert.LPW.F1.exp_QR
#print axioms DyckCert.lazyContinuousComparison
#print axioms DyckCert.LPW.thm20_3_ii
#print axioms DyckCert.LPW.etaSmall
#print axioms DyckCert.tvDist_dist_add_le

#print DyckCert.OneSided.CGMContraction
