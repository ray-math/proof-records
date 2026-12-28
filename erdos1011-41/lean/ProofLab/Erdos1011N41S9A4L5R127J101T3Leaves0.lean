import ProofLab.Erdos1011N41S9A4L5R127J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t3_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 1), (14, true, 1), (15, true, 2), (17, true, 2), (18, true, 18), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 22), (24, true, 1), (28, true, 4), (30, true, 4), (32, true, 4), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 1), (41, true, 4), (43, true, 1), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 1), (48, true, 2), (49, true, 2), (51, true, 4), (54, true, 2), (55, true, 2), (56, true, 4), (59, true, 4), (60, true, 4), (61, true, 1), (62, true, 1), (63, true, 2), (70, false, 18), (71, false, 22)])
    (bcert := [(230, false, 1), (364, false, 1), (372, false, 1), (486, false, 2), (500, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t3_sparse0)
    (cert := [(1, true, 6), (2, true, 2), (3, true, 6), (5, true, 4), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 4), (10, true, 4), (11, true, 6), (14, true, 3), (16, true, 6), (17, true, 4), (18, true, 44), (19, true, 10), (20, true, 10), (21, true, 10), (23, true, 6), (24, true, 3), (25, true, 54), (26, true, 3), (27, true, 3), (29, true, 10), (31, true, 10), (33, true, 4), (34, true, 6), (35, true, 10), (38, true, 6), (39, true, 3), (40, true, 4), (42, true, 10), (43, true, 6), (44, true, 3), (45, true, 2), (46, true, 6), (47, true, 3), (48, true, 3), (49, true, 6), (50, true, 6), (52, true, 2), (53, true, 2), (55, true, 10), (57, true, 10), (58, true, 10), (60, true, 10), (61, true, 3), (62, true, 2), (63, true, 2), (64, true, 6), (65, true, 6), (70, false, 44), (71, true, 6), (72, false, 54)])
    (bcert := [(230, false, 3), (236, false, 3), (492, false, 2), (500, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
