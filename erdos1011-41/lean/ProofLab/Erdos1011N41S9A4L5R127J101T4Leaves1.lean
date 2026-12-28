import ProofLab.Erdos1011N41S9A4L5R127J101T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 4 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 4 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t4_sparse1)
    (cert := [(0, true, 14), (1, true, 14), (4, true, 14), (5, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (12, true, 8), (14, true, 7), (15, true, 7), (17, true, 7), (19, true, 6), (20, true, 2), (23, true, 14), (28, true, 14), (30, true, 8), (35, true, 6), (36, true, 2), (38, true, 8), (41, true, 7), (42, true, 7), (44, true, 28), (45, true, 14), (47, true, 8), (54, true, 8), (60, true, 8), (62, true, 4), (63, true, 4), (65, true, 21), (67, true, 8), (69, true, 7), (71, true, 14), (73, true, 7), (75, true, 7), (76, true, 21), (78, true, 14), (80, true, 8), (83, true, 6), (84, true, 2), (86, true, 6), (88, true, 2), (90, true, 8), (93, true, 8), (95, true, 1), (96, true, 6), (97, true, 14), (98, true, 14), (99, true, 14), (101, true, 6), (102, true, 14), (104, false, 14), (105, true, 21), (107, false, 14), (108, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 4 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 4 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t4_sparse1)
    (cert := [(0, true, 9), (2, true, 1), (3, true, 9), (6, true, 3), (7, true, 8), (8, true, 2), (9, true, 5), (10, true, 1), (11, true, 1), (12, true, 4), (13, true, 1), (14, true, 4), (15, true, 4), (16, true, 1), (17, true, 4), (18, true, 1), (19, true, 4), (21, true, 1), (22, true, 1), (24, true, 6), (25, true, 5), (26, true, 8), (27, true, 1), (29, true, 1), (30, true, 4), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 4), (37, true, 1), (39, true, 4), (40, true, 1), (41, true, 4), (42, true, 4), (43, true, 1), (44, true, 4), (45, true, 7), (46, true, 1), (48, true, 4), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 4), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 4), (61, true, 1), (62, true, 4), (64, true, 1), (65, true, 7), (66, true, 5), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 4), (72, true, 1), (73, true, 4), (74, true, 4), (77, true, 12), (78, true, 8), (79, true, 4), (81, true, 1), (82, true, 4), (85, true, 1), (87, true, 4), (89, true, 1), (91, true, 4), (92, true, 1), (94, true, 4), (96, true, 4), (97, true, 9), (98, true, 9), (99, true, 9), (100, true, 9), (101, true, 5), (102, true, 7), (103, true, 1), (104, false, 7), (106, false, 1), (107, true, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
