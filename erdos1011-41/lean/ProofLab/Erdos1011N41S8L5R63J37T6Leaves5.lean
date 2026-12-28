import ProofLab.Erdos1011N41S8L5R63J37T6Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t6_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t6_sparse5)
    (cert := [(0, true, 140), (1, true, 70), (2, true, 70), (3, true, 30), (4, true, 130), (5, true, 100), (6, true, 10), (7, true, 50), (8, true, 50), (9, true, 10), (10, true, 50), (11, true, 10), (12, true, 130), (13, true, 130), (14, true, 130), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 50), (20, true, 50), (21, true, 10), (22, true, 50), (23, true, 10), (24, true, 52), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 80), (30, true, 80), (31, true, 20), (32, true, 52), (33, true, 60), (34, true, 120), (35, true, 10), (36, true, 80), (37, true, 20), (38, true, 90), (39, true, 90), (40, true, 100), (41, true, 52), (42, true, 10), (43, true, 52), (44, true, 78), (45, true, 26), (46, true, 78), (47, true, 10), (48, true, 10), (49, true, 10), (50, true, 10), (51, true, 37), (52, true, 13), (53, true, 15), (54, true, 140), (55, true, 140), (56, true, 130), (57, true, 10), (59, true, 338)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t6_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
