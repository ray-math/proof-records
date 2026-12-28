import ProofLab.Erdos1011N41S9A4L5R127J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t3_sparse2)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 5), (9, true, 4), (11, true, 4), (12, true, 5), (14, true, 22), (18, true, 8), (19, true, 30), (20, true, 5), (22, true, 5), (25, true, 5), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 3), (30, true, 2), (31, true, 5), (33, true, 5), (36, true, 5), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 5), (42, true, 8), (43, true, 4), (45, true, 8), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 8), (50, true, 5), (54, true, 2), (55, true, 3), (56, true, 5), (60, true, 1), (61, true, 4), (62, true, 1), (64, true, 4), (65, true, 1), (66, true, 3), (68, true, 8), (69, true, 17), (70, true, 8), (71, true, 8), (72, true, 8), (78, false, 22), (79, true, 38)])
    (bcert := [(236, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t3_sparse2)
    (cert := [(1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (8, true, 10), (9, true, 8), (10, true, 8), (13, true, 10), (15, true, 16), (16, true, 60), (17, true, 44), (21, true, 10), (23, true, 10), (24, true, 10), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 10), (31, true, 6), (32, true, 4), (34, true, 10), (35, true, 10), (37, true, 8), (38, true, 8), (39, true, 8), (41, true, 10), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 16), (46, true, 16), (47, true, 8), (49, true, 16), (51, true, 6), (52, true, 4), (53, true, 10), (57, true, 6), (58, true, 4), (59, true, 10), (63, true, 2), (64, true, 8), (65, true, 5), (67, true, 3), (68, true, 16), (69, true, 16), (70, true, 34), (71, true, 16), (72, true, 16), (78, true, 76), (80, false, 44)])
    (bcert := [(244, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
