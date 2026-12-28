import ProofLab.Erdos1011N41S8L5R127J37T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(173, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(173, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse9)
    (cert := [(0, true, 102), (1, true, 38), (2, true, 102), (3, true, 62), (5, true, 14), (6, true, 30), (7, true, 104), (8, true, 40), (11, true, 102), (14, true, 2), (18, true, 104), (19, true, 104), (22, true, 102), (27, true, 2), (31, true, 2), (33, true, 2), (36, true, 104), (37, true, 72), (40, true, 72), (41, true, 30), (42, true, 12), (43, true, 72), (44, true, 44), (45, true, 114), (47, true, 2), (49, true, 102), (52, true, 2), (53, true, 12), (57, true, 2), (59, true, 72), (60, true, 10), (61, true, 32), (64, true, 22), (65, true, 20), (67, true, 42), (70, true, 42), (71, true, 44), (74, true, 2), (77, true, 72), (79, true, 2), (81, true, 2), (85, true, 21), (87, true, 30), (88, true, 64), (89, true, 104), (90, true, 102), (91, true, 2), (112, true, 104), (113, false, 2), (114, false, 12), (115, true, 102), (116, true, 114), (117, true, 208)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse9)
    (cert := [(0, true, 61), (2, true, 91), (4, true, 35), (7, true, 60), (9, true, 41), (10, true, 23), (12, true, 30), (13, true, 29), (15, true, 18), (16, true, 14), (17, true, 30), (20, true, 91), (21, true, 91), (23, true, 7), (24, true, 24), (25, true, 319), (26, true, 29), (28, true, 33), (29, true, 64), (30, true, 29), (32, true, 32), (34, true, 32), (35, true, 48), (36, true, 16), (37, true, 18), (38, true, 453), (39, true, 30), (40, true, 18), (41, true, 6), (43, true, 18), (44, true, 6), (46, true, 30), (48, true, 30), (49, true, 60), (50, true, 1), (51, true, 30), (54, true, 59), (55, true, 28), (56, true, 62), (57, true, 16), (58, true, 18), (59, true, 18), (61, true, 6), (62, true, 16), (63, true, 48), (66, true, 6), (68, true, 6), (69, true, 6), (71, true, 6), (72, true, 31), (73, true, 31), (75, true, 35), (76, true, 78), (78, true, 19), (80, true, 16), (82, true, 16), (83, true, 38), (84, true, 3), (86, true, 12), (88, true, 32), (89, true, 58), (90, true, 30), (92, true, 16), (93, true, 13), (94, true, 16), (95, true, 16), (96, true, 30), (97, true, 31), (98, true, 13), (99, true, 17), (100, true, 30), (101, true, 13), (102, true, 16), (103, true, 16), (104, true, 32), (105, true, 15), (106, true, 16), (107, true, 16), (108, true, 1), (109, true, 13), (110, true, 182), (111, false, 319), (112, true, 16), (114, true, 149), (115, false, 453)])
    (bcert := [(1252, false, 16), (1253, false, 16), (1254, false, 16), (1256, false, 16), (1257, false, 2), (1260, false, 16), (1262, false, 16), (1268, false, 16), (1272, false, 1), (1284, false, 16), (1285, false, 3), (1286, false, 16), (1288, false, 15), (1289, false, 2), (1292, false, 16), (1294, false, 16), (1316, false, 16), (1318, false, 16), (1324, false, 16), (1326, false, 16), (1348, false, 16), (1350, false, 16), (1356, false, 16), (1358, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
