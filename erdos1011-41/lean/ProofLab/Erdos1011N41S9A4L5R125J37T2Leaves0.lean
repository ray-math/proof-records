import ProofLab.Erdos1011N41S9A4L5R125J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R125J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 37 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 37 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R125J37t2_sparse0)
    (cert := [(0, true, 24), (1, true, 3), (3, true, 3), (4, true, 21), (7, true, 69), (9, true, 24), (10, true, 24), (11, true, 12), (12, true, 12), (13, true, 69), (14, true, 12), (15, true, 12), (16, true, 45), (17, true, 24), (18, true, 48), (19, true, 24), (20, true, 24), (21, true, 24), (23, true, 4), (24, true, 48), (26, true, 48), (27, true, 237), (29, true, 48), (30, true, 24), (31, true, 4), (32, true, 48), (34, true, 24), (35, true, 4), (36, true, 48), (37, true, 69), (38, true, 6), (39, true, 21), (41, true, 48), (44, true, 96), (46, true, 4), (47, true, 24), (48, true, 24), (49, true, 4), (51, true, 16), (52, true, 12), (53, true, 21), (54, true, 6), (55, true, 21), (56, true, 18), (58, true, 15), (60, true, 63), (61, true, 14), (62, true, 10), (64, true, 24), (65, true, 24), (66, true, 21), (67, false, 237)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R125J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R125J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R125J37t2_sparse0)
    (cert := [(0, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 1), (12, true, 1), (14, true, 1), (15, true, 1), (17, true, 2), (21, true, 2), (22, true, 2), (25, true, 16), (28, true, 2), (30, true, 4), (33, true, 4), (39, true, 2), (40, true, 2), (42, true, 2), (43, true, 2), (45, true, 4), (48, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (57, true, 2), (59, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R125J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
