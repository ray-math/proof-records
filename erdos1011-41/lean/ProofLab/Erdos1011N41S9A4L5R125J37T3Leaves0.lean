import ProofLab.Erdos1011N41S9A4L5R125J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R125J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 37 3 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 37 3 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R125J37t3_sparse0)
    (cert := [(0, true, 36), (1, true, 16), (3, true, 16), (4, true, 20), (7, true, 92), (9, true, 36), (10, true, 36), (11, true, 18), (12, true, 18), (13, true, 18), (14, true, 18), (15, true, 56), (16, true, 36), (17, true, 72), (18, true, 36), (19, true, 36), (20, true, 36), (22, true, 6), (23, true, 72), (25, true, 52), (26, true, 20), (27, true, 252), (29, true, 72), (30, true, 36), (31, true, 6), (32, true, 72), (34, true, 36), (35, true, 6), (36, true, 72), (37, true, 92), (38, true, 32), (39, true, 20), (41, true, 72), (44, true, 144), (46, true, 6), (47, true, 36), (48, true, 36), (49, true, 6), (51, true, 24), (52, true, 18), (53, true, 20), (54, true, 52), (55, true, 4), (57, true, 8), (59, true, 40), (60, true, 92), (61, true, 21), (62, true, 15), (64, true, 36), (65, true, 36), (66, true, 20), (67, false, 252)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R125J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R125J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 37 3 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 37 3 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R125J37t3_sparse0)
    (cert := [(0, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (16, true, 2), (20, true, 2), (21, true, 2), (24, true, 16), (28, true, 2), (30, true, 4), (33, true, 4), (39, true, 2), (40, true, 2), (42, true, 2), (43, true, 2), (45, true, 4), (48, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (56, true, 2), (58, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R125J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
