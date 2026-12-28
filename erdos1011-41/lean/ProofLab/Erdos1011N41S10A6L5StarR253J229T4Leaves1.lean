import ProofLab.Erdos1011N41S10A6L5StarR253J229T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J229t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J229t4_sparse1)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 5), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 2), (13, true, 8), (14, true, 10), (15, true, 10), (16, true, 5), (17, true, 5), (18, true, 10), (19, true, 2), (20, true, 10), (21, true, 8), (22, true, 2), (23, true, 4), (24, true, 4), (25, true, 2), (26, true, 10), (27, true, 12), (28, true, 5), (29, true, 5), (30, true, 5), (31, true, 5), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J229t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
