import ProofLab.Erdos1011N41S9A4L5R127J101T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 4 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(270, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 4 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(270, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t4_sparse2)
    (cert := [(2, true, 4), (3, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (11, true, 2), (12, true, 2), (14, true, 2), (16, true, 2), (18, true, 4), (19, true, 4), (20, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (34, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (45, true, 4), (46, true, 2), (48, true, 4), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 4), (56, true, 2), (57, true, 2), (60, true, 2), (61, true, 2), (63, true, 2), (64, true, 1), (65, true, 1), (68, true, 2), (70, true, 4), (71, true, 4), (72, true, 4), (73, true, 4), (76, true, 8)])
    (bcert := [(236, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 4 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 4 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t4_sparse2)
    (cert := [(0, true, 1), (1, true, 40), (3, true, 4), (4, true, 36), (5, true, 40), (6, true, 40), (7, true, 40), (8, true, 40), (9, true, 40), (10, true, 35), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 30), (17, true, 5), (20, true, 10), (21, true, 25), (22, true, 35), (24, true, 20), (25, true, 15), (26, true, 206), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 40), (31, true, 36), (32, true, 36), (33, true, 35), (35, true, 35), (37, true, 35), (39, true, 35), (40, true, 20), (42, true, 24), (44, true, 35), (45, true, 36), (47, true, 8), (49, true, 8), (50, true, 36), (52, true, 8), (54, true, 8), (55, true, 35), (57, true, 20), (58, true, 10), (59, true, 5), (60, true, 35), (61, true, 30), (62, true, 5), (63, true, 35), (64, true, 4), (66, true, 11), (67, true, 5), (69, true, 40), (70, true, 40), (72, true, 40), (73, true, 40), (74, true, 112), (75, false, 206)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
