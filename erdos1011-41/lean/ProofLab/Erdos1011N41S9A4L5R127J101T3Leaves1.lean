import ProofLab.Erdos1011N41S9A4L5R127J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t3_sparse1)
    (cert := [(0, true, 2), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 2), (8, true, 2), (9, true, 1), (10, true, 2), (11, true, 2), (12, true, 3), (13, true, 14), (18, true, 3), (20, true, 3), (22, true, 3), (23, true, 6), (24, true, 2), (25, true, 6), (26, true, 2), (27, true, 2), (29, true, 3), (30, true, 3), (32, true, 3), (33, true, 3), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 3), (39, true, 4), (40, true, 2), (41, true, 4), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 4), (46, true, 1), (47, true, 2), (48, true, 1), (49, true, 2), (51, true, 3), (53, true, 3), (55, true, 3), (56, true, 1), (57, true, 1), (58, true, 6), (60, true, 1), (61, true, 6), (62, true, 6), (63, true, 4), (68, false, 14), (69, true, 6), (70, true, 6)])
    (bcert := [(236, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t3_sparse1)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (10, true, 1), (11, true, 1), (12, true, 2), (14, true, 16), (15, true, 4), (16, true, 10), (17, true, 2), (19, true, 2), (21, true, 2), (24, true, 1), (26, true, 1), (27, true, 1), (28, true, 2), (30, true, 2), (31, true, 2), (33, true, 2), (34, true, 1), (35, true, 1), (36, true, 1), (38, true, 2), (39, true, 2), (40, true, 1), (41, true, 2), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 2), (46, true, 2), (48, true, 2), (50, true, 2), (52, true, 2), (54, true, 2), (56, true, 1), (58, true, 2), (59, true, 2), (61, true, 12), (62, true, 2), (63, true, 2), (68, true, 16), (69, false, 4), (70, false, 10)])
    (bcert := [(236, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
