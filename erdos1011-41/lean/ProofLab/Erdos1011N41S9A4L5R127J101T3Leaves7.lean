import ProofLab.Erdos1011N41S9A4L5R127J101T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t3_sparse7)
    (cert := [(0, true, 12), (1, true, 10), (2, true, 10), (4, true, 6), (5, true, 4), (6, true, 14), (7, true, 10), (8, true, 10), (9, true, 2), (10, true, 4), (13, true, 4), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 4), (19, true, 4), (20, true, 11), (21, true, 16), (26, true, 16), (27, true, 12), (28, true, 4), (29, true, 4), (32, true, 4), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 4), (39, true, 4), (41, true, 4), (43, true, 4), (44, true, 6), (45, true, 7), (48, true, 4), (50, true, 7), (51, true, 2), (52, true, 4), (53, true, 1), (54, true, 5), (55, true, 7), (56, true, 6), (57, true, 6), (59, true, 4), (61, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 4), (68, true, 4), (70, true, 2), (71, true, 1), (73, true, 2), (75, true, 2), (76, true, 12), (77, true, 16), (78, true, 10), (79, true, 12), (80, true, 10), (82, true, 31), (84, true, 16), (85, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(278, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(278, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t3_sparse7)
    (cert := [(0, true, 210), (1, true, 210), (3, true, 210), (6, true, 210), (7, true, 210), (8, true, 210), (11, true, 14), (12, true, 106), (14, true, 42), (15, true, 42), (16, true, 42), (18, true, 106), (20, true, 182), (21, true, 224), (22, true, 224), (23, true, 224), (24, true, 182), (25, true, 14), (28, true, 106), (30, true, 106), (31, true, 104), (32, true, 2), (33, true, 42), (34, true, 42), (35, true, 42), (37, true, 106), (38, true, 100), (39, true, 6), (40, true, 106), (42, true, 106), (45, true, 98), (46, true, 154), (47, true, 104), (49, true, 2), (50, true, 168), (51, true, 84), (54, true, 84), (55, true, 182), (56, true, 70), (58, true, 84), (60, true, 106), (61, true, 94), (62, true, 12), (63, true, 4), (64, true, 102), (66, true, 8), (67, true, 98), (69, true, 106), (71, true, 42), (72, true, 53), (74, true, 10), (75, true, 104), (77, true, 210), (78, true, 210), (79, true, 210), (80, true, 210), (82, true, 406), (83, true, 644)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
