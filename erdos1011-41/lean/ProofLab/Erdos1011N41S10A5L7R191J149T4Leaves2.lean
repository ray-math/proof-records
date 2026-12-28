import ProofLab.Erdos1011N41S10A5L7R191J149T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t4_sparse2)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (8, true, 198), (9, true, 198), (10, true, 198), (11, true, 198), (12, true, 198), (13, true, 44), (14, true, 154), (15, true, 90), (16, true, 198), (17, true, 198), (18, true, 90), (19, true, 198), (20, true, 198), (21, true, 54), (22, true, 36), (23, true, 90), (24, true, 22), (25, true, 176), (26, true, 66), (27, true, 22), (28, true, 110), (29, true, 18), (30, true, 54), (31, true, 18), (32, true, 198), (33, true, 22), (34, true, 44), (35, true, 220), (36, true, 110), (37, true, 176), (38, true, 220), (39, true, 22), (40, true, 220), (41, true, 90), (42, true, 90), (43, true, 90), (44, true, 90), (45, true, 90), (46, true, 18), (47, true, 72), (48, true, 45), (49, true, 54), (50, true, 198), (51, true, 396)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J149t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
