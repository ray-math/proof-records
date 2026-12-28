import ProofLab.Erdos1011N41S10A5L5R255J229T6Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t6_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 6 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 6 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t6_sparse1)
    (cert := [(0, true, 40), (1, true, 40), (2, true, 40), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (8, true, 40), (9, true, 18), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 18), (14, true, 18), (15, true, 18), (16, true, 14), (17, true, 4), (18, true, 2), (19, true, 16), (20, true, 20), (21, true, 20), (22, true, 20), (23, true, 40), (24, true, 18), (25, true, 18), (26, true, 14), (27, true, 4), (28, true, 18), (29, true, 18), (30, true, 24), (31, true, 24), (32, true, 12), (33, true, 20), (34, true, 20), (35, true, 20), (36, true, 40), (37, true, 24), (38, true, 24), (39, true, 12), (40, true, 4), (41, true, 44), (42, true, 18), (43, true, 18), (44, true, 4), (45, true, 14), (46, true, 18), (47, true, 18), (48, true, 8), (49, true, 6), (50, true, 4), (51, true, 2), (52, true, 8), (53, true, 8), (54, true, 18), (55, true, 18), (56, true, 18), (57, true, 9), (58, true, 11), (59, true, 40), (60, true, 40), (61, true, 40), (62, true, 40), (63, true, 40), (64, true, 22), (66, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t6_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
