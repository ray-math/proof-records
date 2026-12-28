import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse7)
    (cert := [(0, true, 11), (3, true, 1), (5, true, 10), (6, true, 10), (7, true, 10), (9, true, 1), (10, true, 1), (11, true, 4), (12, true, 1), (13, true, 5), (14, true, 5), (15, true, 1), (16, true, 5), (17, true, 1), (18, true, 4), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 4), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 4), (30, true, 1), (31, true, 1), (32, true, 10), (33, true, 5), (34, true, 6), (35, true, 5), (36, true, 5), (37, true, 12), (38, true, 1), (39, true, 4), (40, true, 2), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 79), (45, true, 1), (46, true, 4), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 4), (52, true, 1), (53, true, 4), (57, true, 14), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (63, true, 5), (64, true, 5), (65, true, 5), (66, true, 4), (67, true, 5), (68, true, 7), (69, true, 3), (70, true, 1), (72, true, 10), (75, true, 6), (76, true, 6), (77, true, 3), (78, true, 10), (80, true, 4), (81, true, 1), (82, true, 4), (83, true, 2), (84, true, 10), (85, true, 2), (87, true, 1), (88, true, 1), (89, true, 1), (90, true, 1), (91, true, 4), (92, true, 1), (93, true, 4), (95, true, 14), (97, true, 1), (98, true, 1), (99, true, 1), (100, true, 1), (101, true, 4), (103, true, 14), (105, true, 1), (107, true, 14), (109, true, 1), (110, true, 4), (111, true, 1), (112, true, 11), (113, true, 11), (114, true, 11), (115, true, 7), (116, true, 11), (117, true, 10), (118, true, 1), (119, false, 4), (120, false, 1), (121, false, 14), (122, false, 1), (124, false, 1), (125, true, 10), (126, true, 6), (127, false, 1), (129, true, 12), (130, false, 3), (132, false, 79)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse7)
    (cert := [(1, true, 1), (2, true, 1), (3, true, 2), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 3), (13, true, 2), (14, true, 2), (16, true, 2), (33, true, 2), (35, true, 2), (36, true, 2), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (62, true, 36), (65, true, 6), (69, true, 6), (71, true, 1), (73, true, 5), (74, true, 1), (77, true, 7), (78, true, 1), (79, true, 3), (84, true, 1), (86, true, 3), (94, true, 1), (96, true, 3), (102, true, 1), (104, true, 3), (106, true, 1), (108, true, 3), (111, true, 2), (112, true, 1), (115, true, 1), (116, true, 1), (117, true, 1), (121, false, 4), (135, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
