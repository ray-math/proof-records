import ProofLab.Erdos1011N41S8L5R63J37T3Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse12)
    (cert := [(0, true, 4), (1, true, 8), (2, true, 2), (3, true, 4), (4, true, 2), (6, true, 2), (12, true, 2), (16, true, 2), (20, true, 2), (21, true, 20), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (30, true, 2), (32, true, 26), (36, true, 2), (38, true, 4), (40, true, 4), (42, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (52, true, 2), (54, true, 4), (55, true, 2), (56, true, 22), (57, true, 2), (58, true, 2), (59, true, 2), (61, true, 2), (64, true, 4), (65, true, 8), (69, true, 2), (70, true, 2), (73, true, 2), (74, true, 4), (75, true, 2), (76, true, 2), (77, true, 2), (80, true, 2), (84, true, 1), (85, true, 4), (86, true, 24), (87, true, 2), (89, true, 2), (108, true, 4), (110, false, 26), (111, false, 4), (112, false, 20), (114, false, 4), (115, true, 4), (116, true, 10), (118, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse12)
    (cert := [(0, true, 91), (2, true, 1), (3, true, 120), (5, true, 60), (6, true, 59), (7, true, 30), (8, true, 105), (9, true, 26), (10, true, 4), (11, true, 29), (12, true, 61), (13, true, 15), (14, true, 4), (15, true, 15), (17, true, 15), (18, true, 32), (19, true, 4), (22, true, 26), (23, true, 8), (28, true, 32), (29, true, 32), (31, true, 32), (32, true, 309), (33, true, 15), (34, true, 4), (35, true, 15), (37, true, 663), (38, true, 123), (39, true, 3), (41, true, 4), (43, true, 30), (44, true, 199), (45, true, 30), (46, true, 4), (47, true, 34), (49, true, 29), (51, true, 3), (52, true, 32), (53, true, 3), (54, true, 572), (55, true, 45), (56, true, 4), (58, true, 63), (60, true, 45), (62, true, 30), (63, true, 481), (66, true, 30), (67, true, 32), (68, true, 4), (69, true, 63), (71, true, 14), (72, true, 20), (74, true, 93), (76, true, 48), (78, true, 32), (79, true, 32), (81, true, 51), (82, true, 4), (83, true, 11), (85, true, 91), (86, true, 116), (87, true, 30), (88, true, 3), (90, true, 29), (91, true, 29), (92, true, 29), (93, true, 29), (94, true, 29), (95, true, 29), (96, true, 29), (97, true, 29), (98, true, 29), (99, true, 29), (100, true, 29), (101, true, 29), (102, true, 29), (103, true, 29), (104, true, 29), (105, true, 29), (106, true, 29), (107, true, 29), (108, true, 572), (109, false, 4), (110, false, 309), (111, false, 123), (112, false, 4), (113, true, 648), (114, true, 259), (115, false, 526)])
    (bcert := [(1188, false, 29), (1189, false, 29), (1190, false, 29), (1192, false, 29), (1196, false, 29), (1197, false, 29), (1198, false, 29), (1204, false, 29), (1206, false, 29), (1220, false, 29), (1222, false, 29), (1224, false, 29), (1228, false, 29), (1230, false, 29), (1252, false, 29), (1253, false, 29), (1254, false, 29), (1256, false, 29), (1260, false, 29), (1262, false, 29), (1268, false, 29), (1270, false, 29), (1284, false, 29), (1288, false, 29), (1316, false, 29), (1318, false, 29), (1324, false, 29), (1326, false, 29), (1332, false, 29), (1334, false, 29)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
