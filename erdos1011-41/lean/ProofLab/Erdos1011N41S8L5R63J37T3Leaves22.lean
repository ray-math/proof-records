import ProofLab.Erdos1011N41S8L5R63J37T3Sparse22

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse22)
    (cert := [(0, true, 690), (3, true, 774), (4, true, 758), (5, true, 370), (6, true, 526), (7, true, 510), (8, true, 332), (9, true, 186), (10, true, 74), (11, true, 72), (12, true, 52), (13, true, 12), (14, true, 52), (15, true, 68), (18, true, 52), (20, true, 12), (21, true, 478), (22, true, 582), (23, true, 454), (24, true, 188), (26, true, 36), (27, true, 1104), (28, true, 52), (29, true, 3376), (31, true, 48), (33, true, 52), (34, true, 176), (37, true, 902), (38, true, 248), (39, true, 618), (40, true, 48), (42, true, 490), (43, true, 260), (45, true, 36), (46, true, 702), (47, true, 494), (51, true, 526), (52, true, 494), (54, true, 176), (55, true, 52), (56, true, 52), (58, true, 494), (60, true, 104), (61, true, 36), (62, true, 526), (63, true, 36), (65, true, 442), (68, true, 968), (69, true, 36), (70, true, 312), (71, true, 36), (72, true, 36), (73, true, 72), (74, true, 88), (77, true, 52), (78, true, 169), (79, true, 514), (80, true, 598), (81, true, 442), (82, true, 68), (83, true, 12), (84, true, 72), (85, true, 108), (86, true, 36), (87, true, 36), (88, true, 108), (89, true, 36), (90, true, 36), (91, true, 180), (92, true, 36), (93, true, 72), (94, true, 108), (95, true, 36), (96, true, 72), (97, true, 36), (98, true, 72), (99, true, 36), (100, true, 180), (101, true, 36), (102, true, 36), (103, true, 72), (104, true, 36), (105, true, 36), (106, true, 36), (107, true, 36), (108, true, 36), (109, true, 72), (110, true, 72), (111, true, 702), (113, false, 1104), (114, false, 248), (115, true, 1060), (116, true, 618), (117, false, 3376), (118, true, 850)])
    (bcert := [(1188, false, 72), (1189, false, 72), (1190, false, 72), (1192, false, 72), (1196, false, 72), (1198, false, 72), (1204, false, 72), (1206, false, 36), (1220, false, 72), (1222, false, 36), (1224, false, 72), (1228, false, 36), (1230, false, 36), (1252, false, 36), (1253, false, 36), (1254, false, 36), (1256, false, 36), (1260, false, 36), (1262, false, 36), (1268, false, 36), (1270, false, 36), (1284, false, 36), (1288, false, 36), (1316, false, 36), (1332, false, 36)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse22_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse22)
    (cert := [(0, true, 7), (1, true, 6), (2, true, 6), (3, true, 7), (6, true, 6), (8, true, 3), (10, true, 1), (12, true, 4), (14, true, 4), (16, true, 1), (17, true, 2), (18, true, 4), (19, true, 2), (22, true, 7), (25, true, 1), (27, true, 31), (28, true, 4), (30, true, 6), (32, true, 21), (35, true, 1), (36, true, 2), (37, true, 4), (38, true, 4), (39, true, 7), (41, true, 6), (44, true, 1), (46, true, 5), (47, true, 2), (48, true, 6), (49, true, 2), (50, true, 6), (53, true, 10), (54, true, 1), (57, true, 8), (58, true, 3), (59, true, 7), (60, true, 8), (62, true, 6), (64, true, 6), (66, true, 5), (67, true, 7), (70, true, 5), (75, true, 4), (76, true, 1), (77, true, 2), (80, true, 6), (81, true, 6), (82, true, 1), (111, true, 5), (113, false, 31), (114, false, 6), (115, true, 7), (116, true, 7), (117, true, 6), (118, false, 6), (119, false, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse22_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
