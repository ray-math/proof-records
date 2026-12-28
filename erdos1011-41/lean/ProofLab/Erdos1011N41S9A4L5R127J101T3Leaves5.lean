import ProofLab.Erdos1011N41S9A4L5R127J101T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t3_sparse5)
    (cert := [(0, true, 7), (2, true, 3), (3, true, 1), (4, true, 18), (6, true, 5), (7, true, 1), (9, true, 1), (10, true, 6), (12, true, 1), (13, true, 3), (14, true, 3), (15, true, 1), (16, true, 3), (17, true, 1), (18, true, 6), (19, true, 1), (20, true, 1), (21, true, 18), (22, true, 12), (23, true, 18), (24, true, 12), (25, true, 38), (28, true, 1), (30, true, 6), (32, true, 1), (34, true, 1), (36, true, 1), (38, true, 1), (40, true, 6), (42, true, 1), (44, true, 6), (45, true, 1), (46, true, 3), (47, true, 3), (48, true, 1), (49, true, 3), (50, true, 1), (51, true, 1), (52, true, 6), (53, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 6), (61, true, 1), (62, true, 1), (63, true, 1), (65, true, 1), (66, true, 6), (67, true, 1), (69, true, 6), (70, true, 1), (71, true, 3), (72, true, 4), (73, true, 2), (74, true, 6), (75, true, 3), (76, true, 1), (77, true, 5), (78, true, 1), (79, true, 4), (82, true, 2), (83, true, 4), (84, true, 5), (85, true, 6), (86, true, 6), (88, true, 1), (89, true, 6), (90, true, 1), (93, true, 6), (95, true, 1), (97, true, 6), (99, true, 1), (100, true, 6), (102, true, 3), (104, true, 1), (105, true, 7), (106, true, 19), (107, true, 7), (108, true, 7), (109, true, 6), (110, true, 1), (111, false, 1), (112, true, 48), (113, false, 1), (114, false, 12), (115, false, 1), (116, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t3_sparse5)
    (cert := [(0, true, 9), (1, true, 1), (2, true, 7), (3, true, 3), (4, true, 30), (5, true, 2), (6, true, 5), (7, true, 1), (8, true, 1), (10, true, 5), (11, true, 1), (13, true, 4), (14, true, 4), (15, true, 1), (16, true, 4), (17, true, 1), (18, true, 5), (19, true, 1), (20, true, 1), (21, true, 28), (22, true, 26), (23, true, 30), (24, true, 22), (26, true, 8), (27, true, 1), (29, true, 5), (31, true, 1), (33, true, 1), (35, true, 1), (37, true, 1), (39, true, 5), (41, true, 1), (43, true, 5), (45, true, 1), (46, true, 4), (47, true, 4), (48, true, 1), (49, true, 4), (50, true, 6), (51, true, 1), (52, true, 5), (53, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 3), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (66, true, 5), (67, true, 1), (68, true, 3), (69, true, 2), (70, true, 1), (71, true, 4), (72, true, 8), (74, true, 5), (75, true, 3), (77, true, 9), (78, true, 1), (79, true, 1), (80, true, 2), (81, true, 1), (82, true, 4), (83, true, 1), (84, true, 11), (85, true, 8), (87, true, 5), (88, true, 1), (89, true, 5), (90, true, 1), (91, true, 3), (92, true, 2), (94, true, 1), (96, true, 5), (98, true, 1), (101, true, 5), (102, true, 1), (103, true, 3), (104, true, 4), (105, true, 9), (106, true, 31), (107, true, 9), (108, true, 9), (109, true, 8), (110, true, 1), (111, false, 1), (112, true, 84), (113, false, 1), (114, false, 22), (115, false, 6), (116, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
