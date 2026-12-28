import ProofLab.Erdos1011N41S8L5R127J101T5Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t5_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 5 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 5 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t5_sparse5)
    (cert := [(0, true, 26), (2, true, 26), (3, true, 22), (4, true, 18), (5, true, 56), (6, true, 4), (8, true, 8), (9, true, 8), (12, true, 8), (13, true, 98), (14, true, 12), (16, true, 2), (17, true, 2), (18, true, 42), (21, true, 2), (22, true, 2), (25, true, 12), (26, true, 12), (28, true, 14), (29, true, 4), (30, true, 14), (33, true, 6), (34, true, 8), (35, true, 14), (36, true, 22), (37, true, 6), (38, true, 4), (39, true, 4), (41, true, 4), (42, true, 4), (46, true, 4), (47, true, 4), (48, true, 8), (49, true, 4), (50, true, 22), (51, true, 22), (52, true, 22), (53, true, 14), (54, true, 4), (55, true, 4), (57, true, 8), (58, true, 4), (59, true, 8), (60, true, 4), (61, true, 7), (62, true, 30), (63, true, 34), (64, true, 30), (65, true, 26), (66, true, 72), (67, true, 14), (68, true, 4), (70, true, 4), (71, true, 4), (72, true, 4), (75, true, 4), (76, true, 4), (77, true, 8), (78, true, 4), (79, true, 4), (80, true, 4), (81, true, 8), (82, true, 4), (83, true, 8), (84, true, 4), (85, true, 4), (87, true, 4), (88, true, 4), (91, true, 4), (92, true, 4), (93, true, 18), (95, true, 66), (96, true, 4), (97, false, 98), (98, false, 46)])
    (bcert := [(1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1268, false, 4), (1284, false, 4), (1286, false, 4), (1288, false, 4), (1316, false, 4), (1317, false, 4), (1318, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t5_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t5_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 5 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 5 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t5_sparse5)
    (cert := [(0, true, 58), (1, true, 2), (2, true, 26), (3, true, 37), (7, true, 13), (10, true, 8), (11, true, 14), (12, true, 13), (13, true, 30), (14, true, 8), (15, true, 14), (19, true, 44), (20, true, 44), (23, true, 10), (24, true, 3), (26, true, 8), (27, true, 14), (28, true, 30), (29, true, 7), (30, true, 30), (31, true, 7), (32, true, 10), (33, true, 13), (34, true, 7), (35, true, 30), (36, true, 57), (38, true, 14), (39, true, 7), (40, true, 7), (43, true, 1), (44, true, 7), (45, true, 7), (46, true, 7), (48, true, 1), (49, true, 7), (50, true, 44), (51, true, 51), (52, true, 51), (53, true, 30), (55, true, 7), (56, true, 7), (59, true, 1), (60, true, 7), (61, true, 15), (62, true, 51), (63, true, 51), (64, true, 44), (65, true, 44), (66, true, 65), (67, true, 30), (68, true, 7), (69, true, 7), (70, true, 7), (71, true, 7), (72, true, 1), (73, true, 7), (74, true, 7), (75, true, 7), (77, true, 1), (78, true, 7), (80, true, 7), (81, true, 7), (83, true, 1), (84, true, 7), (86, true, 1), (87, true, 7), (88, true, 6), (89, true, 7), (90, true, 7), (91, true, 7), (93, true, 41), (95, true, 146), (96, true, 7), (97, false, 30), (98, true, 88)])
    (bcert := [(1252, false, 7), (1253, false, 7), (1254, false, 7), (1256, false, 7), (1257, false, 7), (1260, false, 7), (1268, false, 7), (1284, false, 7), (1286, false, 6), (1300, false, 7), (1316, false, 7), (1318, false, 6), (1332, false, 7), (1348, false, 7), (1350, false, 6), (1364, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t5_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
