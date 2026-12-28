import ProofLab.Erdos1011N41S8L5R127J37T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse8)
    (cert := [(1, true, 8), (2, true, 2), (3, true, 5), (4, true, 3), (5, true, 2), (6, true, 8), (7, true, 3), (8, true, 7), (9, true, 2), (10, true, 1), (11, true, 2), (12, true, 1), (14, true, 1), (15, true, 2), (16, true, 6), (17, true, 6), (18, true, 6), (20, true, 1), (21, true, 56), (22, true, 1), (23, true, 2), (25, true, 7), (26, true, 2), (27, true, 3), (28, true, 2), (29, true, 1), (30, true, 3), (31, true, 1), (33, true, 6), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 6), (38, true, 1), (40, true, 6), (42, true, 65), (44, true, 12), (45, true, 1), (46, true, 12), (48, true, 24), (49, true, 1), (50, true, 8), (51, true, 1), (54, true, 2), (55, true, 6), (56, true, 6), (59, true, 4), (60, true, 2), (63, true, 1), (69, true, 6), (70, true, 1), (72, true, 6), (73, true, 18), (74, true, 1), (75, true, 2), (76, true, 1), (78, true, 2), (81, true, 6), (83, true, 6), (84, true, 4), (85, true, 1), (86, true, 1), (88, true, 1), (89, true, 1), (95, true, 1), (98, true, 1), (100, true, 1), (102, true, 1), (105, true, 1), (106, true, 12), (107, false, 56), (111, true, 6), (112, false, 65)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1284, false, 1), (1288, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1320, false, 1), (1324, false, 1), (1326, false, 1), (1332, false, 1), (1334, false, 1), (1348, false, 1), (1352, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(173, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(173, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse8)
    (cert := [(0, true, 79), (1, true, 136), (2, true, 23), (3, true, 80), (4, true, 23), (6, true, 3), (11, true, 113), (13, true, 23), (14, true, 7), (16, true, 391), (17, true, 83), (18, true, 384), (19, true, 308), (20, true, 30), (21, true, 743), (23, true, 53), (24, true, 30), (25, true, 30), (26, true, 53), (27, true, 53), (28, true, 53), (29, true, 60), (30, true, 113), (31, true, 60), (32, true, 83), (33, true, 26), (37, true, 26), (39, true, 26), (40, true, 26), (41, true, 56), (43, true, 106), (47, true, 26), (52, true, 23), (53, true, 83), (56, true, 26), (57, true, 1), (58, true, 25), (61, true, 1), (62, true, 25), (63, true, 23), (64, true, 26), (65, true, 26), (66, true, 56), (67, true, 13), (68, true, 17), (71, true, 23), (73, true, 26), (74, true, 23), (75, true, 23), (76, true, 23), (77, true, 30), (78, true, 83), (79, true, 30), (80, true, 13), (82, true, 136), (83, true, 79), (84, true, 23), (86, true, 30), (87, true, 30), (89, true, 83), (90, true, 23), (91, true, 30), (92, true, 30), (93, true, 23), (94, true, 23), (95, true, 23), (96, true, 23), (97, true, 30), (98, true, 83), (99, true, 30), (100, true, 30), (101, true, 3), (102, true, 23), (103, true, 30), (104, true, 27), (106, true, 474), (107, false, 743), (108, true, 83), (109, false, 308), (110, false, 23), (111, true, 384), (112, true, 106), (113, false, 53)])
    (bcert := [(1252, false, 30), (1253, false, 30), (1254, false, 30), (1256, false, 30), (1257, false, 30), (1260, false, 30), (1261, false, 7), (1262, false, 30), (1268, false, 30), (1284, false, 30), (1285, false, 30), (1286, false, 7), (1288, false, 30), (1289, false, 30), (1292, false, 7), (1293, false, 7), (1294, false, 7), (1316, false, 30), (1317, false, 30), (1348, false, 30), (1349, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
