import ProofLab.Erdos1011N41S9A4L5R63J37T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R63J37t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R63J37t3_sparse6)
    (cert := [(3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 6), (16, true, 12), (17, true, 12), (18, true, 12), (20, true, 8), (21, true, 6), (22, true, 6), (23, true, 8), (25, true, 8), (27, true, 60), (29, true, 8), (31, true, 6), (34, true, 8), (36, true, 6), (37, true, 6), (38, true, 4), (40, true, 4), (41, true, 8), (43, true, 6), (45, true, 8), (46, true, 6), (47, true, 6), (48, true, 8), (49, true, 8), (52, true, 8), (53, true, 12), (56, true, 6), (57, true, 8), (59, true, 12), (61, true, 6), (62, true, 12), (63, true, 6), (64, true, 8), (65, true, 1), (67, true, 4), (68, true, 1), (70, true, 12), (71, true, 12), (72, true, 36), (73, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R63J37t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R63J37t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R63J37t3_sparse6)
    (cert := [(0, true, 32), (1, true, 36), (2, true, 20), (3, true, 52), (4, true, 52), (5, true, 52), (6, true, 52), (9, true, 52), (11, true, 16), (13, true, 16), (14, true, 20), (15, true, 6), (16, true, 52), (17, true, 52), (18, true, 52), (19, true, 16), (21, true, 26), (22, true, 26), (23, true, 4), (24, true, 12), (25, true, 8), (26, true, 8), (28, true, 52), (30, true, 16), (32, true, 26), (33, true, 16), (35, true, 26), (37, true, 26), (39, true, 16), (42, true, 16), (43, true, 26), (44, true, 16), (46, true, 26), (47, true, 26), (48, true, 16), (50, true, 12), (51, true, 4), (52, true, 16), (53, true, 10), (54, true, 32), (55, true, 10), (56, true, 26), (58, true, 16), (59, true, 26), (60, true, 52), (62, true, 52), (63, true, 26), (64, true, 16), (66, true, 5), (67, true, 16), (69, true, 5), (70, true, 52), (71, true, 52), (72, true, 156), (73, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R63J37t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
