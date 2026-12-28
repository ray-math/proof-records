import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse1)
    (cert := [(0, true, 56), (1, true, 230), (2, true, 178), (4, true, 234), (6, true, 230), (7, true, 1300), (8, true, 12), (9, true, 138), (10, true, 230), (14, true, 218), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 92), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 92), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 4), (31, true, 230), (34, true, 92), (35, true, 230), (36, true, 4), (37, true, 222), (38, true, 8), (39, true, 92), (40, true, 4), (41, true, 92), (42, true, 138), (43, true, 46), (44, true, 138), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 276), (50, true, 2880), (51, true, 4), (52, true, 4), (53, true, 62), (54, true, 30), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 864), (60, true, 1070), (63, true, 92), (65, true, 230), (66, true, 4), (68, true, 214), (69, true, 16), (70, true, 92), (71, true, 4), (72, true, 92), (73, true, 322), (74, true, 4), (75, true, 4), (76, true, 4), (77, true, 4), (78, true, 230), (80, true, 92), (82, true, 230), (83, true, 4), (84, true, 12), (85, true, 218), (86, true, 92), (87, true, 4), (88, true, 92), (89, true, 322), (90, true, 4), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 92), (95, true, 460), (98, true, 92), (99, true, 322), (101, true, 230), (102, true, 226), (103, true, 4), (104, true, 4), (105, true, 20), (107, true, 440), (108, true, 218), (109, true, 12), (110, true, 92), (111, true, 322), (112, true, 4), (113, true, 322), (114, true, 4), (115, true, 46), (116, true, 69), (118, true, 234), (119, true, 234), (120, true, 230), (121, true, 4), (122, false, 276), (123, false, 230), (124, false, 2880), (126, true, 864), (128, false, 1300)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse1)
    (cert := [(0, true, 6), (3, true, 6), (4, true, 34), (5, true, 2), (8, true, 4), (10, true, 6), (11, true, 6), (12, true, 2), (13, true, 34), (14, true, 2), (15, true, 4), (19, true, 2), (26, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 4), (38, true, 4), (39, true, 2), (41, true, 2), (42, true, 4), (44, true, 4), (49, true, 6), (50, true, 70), (54, true, 2), (59, true, 34), (61, true, 34), (62, true, 30), (63, true, 2), (64, true, 4), (67, true, 28), (69, true, 4), (70, true, 2), (72, true, 2), (73, true, 8), (79, true, 4), (80, true, 2), (81, true, 4), (84, true, 2), (85, true, 2), (86, true, 2), (88, true, 2), (89, true, 8), (94, true, 2), (96, true, 4), (97, true, 6), (98, true, 2), (99, true, 8), (100, true, 10), (105, true, 6), (106, true, 4), (108, true, 2), (110, true, 2), (111, true, 8), (113, true, 8), (116, true, 1), (117, true, 2), (118, true, 6), (119, true, 4), (120, true, 6), (122, false, 6), (123, false, 2), (124, false, 70), (126, true, 34), (127, false, 28), (128, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
