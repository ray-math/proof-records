import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse8)
    (cert := [(1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (9, true, 1), (11, true, 1), (14, true, 1), (18, true, 1), (20, true, 1), (23, true, 1), (26, true, 1), (28, true, 1), (31, true, 1), (37, true, 1), (38, true, 22), (40, true, 1), (42, true, 3), (43, true, 9), (44, true, 1), (45, true, 6), (47, true, 5), (49, true, 1), (52, true, 2), (54, true, 1), (55, true, 1), (62, true, 1), (65, true, 19), (66, true, 19), (72, true, 1), (77, true, 1), (83, true, 1), (85, true, 1), (89, true, 1), (92, true, 1), (94, true, 1), (99, true, 1), (102, true, 1), (111, true, 1), (112, true, 1), (113, true, 1), (116, true, 1), (117, false, 1), (119, false, 1), (123, true, 22), (124, true, 1), (125, false, 4), (126, true, 1), (127, true, 6), (128, false, 5), (129, true, 9), (130, true, 2), (131, false, 1), (132, false, 20), (133, true, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse8)
    (cert := [(0, true, 20), (3, true, 20), (4, true, 18), (5, true, 18), (6, true, 18), (8, true, 2), (10, true, 2), (12, true, 2), (13, true, 9), (15, true, 9), (16, true, 2), (17, true, 9), (19, true, 2), (21, true, 2), (22, true, 2), (24, true, 2), (25, true, 2), (27, true, 2), (29, true, 2), (30, true, 2), (32, true, 2), (33, true, 2), (34, true, 9), (35, true, 2), (36, true, 2), (39, true, 9), (40, true, 18), (41, true, 9), (42, true, 2), (43, true, 9), (44, true, 9), (45, true, 32), (46, true, 2), (47, true, 14), (48, true, 2), (50, true, 2), (51, true, 2), (52, true, 14), (53, true, 2), (54, true, 14), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 18), (60, true, 2), (61, true, 2), (63, true, 2), (64, true, 2), (67, true, 27), (68, true, 20), (69, true, 9), (70, true, 9), (71, true, 9), (73, true, 9), (74, true, 12), (75, true, 6), (76, true, 2), (78, true, 18), (79, true, 11), (80, true, 11), (81, true, 5), (82, true, 18), (84, true, 2), (86, true, 18), (87, true, 2), (88, true, 2), (90, true, 2), (91, true, 2), (93, true, 2), (95, true, 9), (96, true, 9), (97, true, 2), (98, true, 2), (100, true, 2), (101, true, 2), (103, true, 18), (104, true, 2), (105, true, 9), (106, true, 9), (107, true, 2), (108, true, 9), (109, true, 29), (110, true, 29), (111, true, 20), (112, true, 20), (113, true, 29), (114, true, 18), (115, true, 2), (117, false, 9), (118, false, 2), (119, false, 18), (120, false, 2), (122, false, 2), (124, true, 18), (125, false, 4), (127, true, 32), (128, false, 16), (129, true, 9), (130, true, 14), (131, false, 16), (132, true, 47)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
