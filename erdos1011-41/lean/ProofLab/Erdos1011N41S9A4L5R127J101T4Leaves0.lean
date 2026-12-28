import ProofLab.Erdos1011N41S9A4L5R127J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 4 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 4 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t4_sparse0)
    (cert := [(7, true, 2), (20, true, 5), (34, true, 3), (36, true, 2), (43, true, 1), (49, false, 6)])
    (bcert := [(230, false, 1), (236, false, 1), (244, false, 1), (358, false, 1), (364, false, 1), (486, false, 3), (492, false, 3), (494, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 4 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 4 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t4_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 2), (13, true, 2), (14, true, 10), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 1), (19, true, 1), (21, true, 4), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 3), (28, true, 2), (29, true, 1), (30, true, 2), (31, true, 1), (32, true, 1), (33, true, 3), (35, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 1), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, false, 2), (49, true, 3), (51, false, 2), (52, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
