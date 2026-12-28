import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse1)
    (cert := [(0, true, 68), (1, true, 44), (4, true, 60), (5, true, 90), (6, true, 94), (7, true, 12), (8, true, 6), (9, true, 126), (10, true, 114), (11, true, 120), (12, true, 2), (13, true, 2), (14, true, 72), (16, true, 2), (17, true, 54), (18, true, 54), (19, true, 2), (20, true, 54), (21, true, 2), (22, true, 72), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 54), (29, true, 18), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (37, true, 2), (38, true, 2), (40, true, 1098), (41, true, 54), (42, true, 126), (43, true, 54), (44, true, 2), (45, true, 54), (46, true, 126), (47, true, 2), (48, true, 72), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 72), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 72), (60, true, 2), (62, true, 72), (63, true, 198), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 72), (69, true, 72), (70, true, 36), (71, true, 72), (72, true, 72), (73, true, 72), (74, true, 36), (75, true, 2), (76, true, 84), (77, true, 24), (78, true, 74), (79, true, 74), (80, true, 32), (81, true, 108), (82, true, 72), (83, true, 2), (84, true, 72), (86, true, 198), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 72), (92, true, 2), (93, true, 54), (95, true, 18), (97, true, 198), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 72), (104, true, 198), (105, true, 2), (107, true, 126), (109, true, 36), (110, true, 36), (111, true, 2), (112, true, 54), (114, true, 9), (116, true, 56), (117, true, 128), (118, true, 38), (119, true, 34), (120, true, 128), (121, true, 126), (122, true, 2), (123, false, 72), (124, false, 2), (125, false, 198), (126, false, 2), (128, false, 2), (129, false, 1098), (130, false, 72), (131, true, 126), (132, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse1)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 19), (3, true, 19), (4, true, 18), (7, true, 1), (8, true, 1), (9, true, 20), (10, true, 20), (11, true, 20), (15, true, 8), (17, true, 9), (18, true, 9), (20, true, 9), (22, true, 8), (28, true, 8), (34, true, 20), (35, true, 21), (36, true, 21), (39, true, 1), (40, true, 136), (41, true, 9), (43, true, 9), (45, true, 9), (48, true, 8), (54, true, 8), (59, true, 8), (61, true, 8), (63, true, 28), (68, true, 11), (69, true, 11), (70, true, 7), (71, true, 8), (72, true, 11), (73, true, 11), (74, true, 7), (76, true, 18), (78, true, 12), (79, true, 11), (80, true, 6), (81, true, 18), (82, true, 8), (85, true, 8), (86, true, 28), (91, true, 8), (94, true, 8), (96, true, 4), (97, true, 24), (103, true, 8), (104, true, 28), (106, true, 4), (108, true, 12), (110, true, 12), (112, true, 7), (113, true, 2), (115, true, 1), (116, true, 1), (117, true, 1), (118, true, 20), (119, true, 20), (120, true, 13), (121, true, 20), (123, false, 8), (125, false, 28), (127, false, 1), (129, false, 136), (130, true, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
