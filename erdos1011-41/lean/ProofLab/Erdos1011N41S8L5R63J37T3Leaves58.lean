import ProofLab.Erdos1011N41S8L5R63J37T3Sparse58

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf116 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse58)
    (cert := [(0, true, 96), (1, true, 125), (2, true, 53), (3, true, 113), (4, true, 96), (7, true, 12), (10, true, 29), (11, true, 56), (12, true, 56), (13, true, 12), (14, true, 28), (15, true, 56), (16, true, 57), (18, true, 84), (19, true, 125), (21, true, 12), (23, true, 27), (24, true, 2), (26, true, 505), (28, true, 84), (29, true, 56), (30, true, 12), (31, true, 28), (33, true, 56), (34, true, 57), (42, true, 12), (43, true, 12), (47, true, 29), (51, true, 113), (52, true, 113), (54, true, 140), (56, true, 28), (57, true, 40), (58, true, 65), (59, true, 12), (61, true, 112), (64, true, 40), (65, true, 40), (66, true, 60), (67, true, 141), (73, true, 84), (75, true, 12), (79, true, 29), (82, true, 14), (84, true, 28), (85, true, 113), (86, true, 84), (87, true, 84), (88, true, 12), (89, true, 29), (124, true, 226), (125, true, 84), (126, false, 12), (127, false, 561), (128, true, 209)])
    (bcert := [(300, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse58_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf117 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse58)
    (cert := [(0, true, 29), (1, true, 43), (3, true, 26), (5, true, 21), (6, true, 31), (7, true, 12), (8, true, 7), (9, true, 12), (11, true, 6), (12, true, 6), (15, true, 6), (17, true, 3), (20, true, 12), (22, true, 5), (24, true, 12), (25, true, 3), (27, true, 29), (28, true, 12), (29, true, 6), (32, true, 132), (35, true, 14), (36, true, 17), (37, true, 339), (38, true, 5), (39, true, 14), (40, true, 5), (41, true, 17), (44, true, 19), (45, true, 14), (46, true, 12), (48, true, 26), (49, true, 17), (50, true, 43), (51, true, 26), (52, true, 26), (53, true, 18), (55, true, 12), (56, true, 18), (60, true, 5), (62, true, 5), (63, true, 2), (65, true, 18), (68, true, 26), (69, true, 17), (70, true, 17), (71, true, 14), (72, true, 17), (73, true, 29), (74, true, 14), (76, true, 25), (77, true, 14), (78, true, 12), (80, true, 26), (81, true, 23), (83, true, 6), (85, true, 24), (86, true, 38), (87, true, 12), (90, true, 14), (91, true, 3), (92, true, 5), (93, true, 12), (94, true, 3), (95, true, 14), (96, true, 17), (97, true, 5), (98, true, 14), (99, true, 5), (100, true, 5), (101, true, 14), (102, true, 19), (103, true, 14), (104, true, 12), (105, true, 26), (106, true, 17), (107, true, 14), (108, true, 17), (109, true, 5), (110, true, 14), (111, true, 5), (112, true, 5), (113, true, 14), (114, true, 19), (115, true, 14), (116, true, 12), (117, true, 26), (118, true, 17), (119, true, 14), (120, true, 12), (121, true, 5), (122, true, 14), (123, true, 43), (124, true, 52), (125, true, 12), (126, false, 14), (127, true, 23), (128, false, 339), (129, false, 138)])
    (bcert := [(1188, false, 14), (1189, false, 14), (1190, false, 14), (1192, false, 14), (1193, false, 14), (1196, false, 14), (1197, false, 14), (1198, false, 14), (1204, false, 14), (1220, false, 14), (1221, false, 9), (1224, false, 9), (1225, false, 9), (1236, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse58_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
