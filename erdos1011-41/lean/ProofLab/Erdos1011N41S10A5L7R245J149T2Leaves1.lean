import ProofLab.Erdos1011N41S10A5L7R245J149T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R245J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 245 149 2 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 245 149 2 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R245J149t2_sparse1)
    (cert := [(0, true, 60), (1, true, 20), (2, true, 60), (3, true, 30), (4, true, 40), (5, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 60), (10, true, 36), (11, true, 12), (12, true, 36), (13, true, 12), (14, true, 50), (15, true, 60), (16, true, 60), (17, true, 60), (18, true, 60), (19, true, 24), (20, true, 24), (21, true, 48), (22, true, 20), (23, true, 30), (24, true, 50), (25, true, 36), (26, true, 12), (27, true, 48), (28, true, 48), (29, true, 60), (30, true, 48), (31, true, 12), (32, true, 36), (33, true, 24), (34, true, 24), (35, true, 60), (36, true, 10), (37, true, 40), (38, true, 40), (39, true, 10), (40, true, 50), (41, true, 10), (42, true, 40), (43, true, 20), (44, true, 30), (45, true, 20), (46, true, 30), (47, true, 19), (48, true, 5), (49, true, 6), (50, true, 60), (51, true, 60), (52, true, 30), (53, true, 60), (54, true, 60), (55, true, 240)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R245J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
