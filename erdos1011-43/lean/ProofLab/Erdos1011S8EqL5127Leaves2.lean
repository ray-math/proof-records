import ProofLab.Erdos1011S8EqL5127RowsEq
import ProofLab.Erdos1011S8EqLeaf

/- 자동 생성 (s8eq_leaf_emit.py): l5_127 잎 8개 (파트 2). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 12), (21, true, 7), (25, true, 12), (36, true, 5), (39, true, 8), (46, true, 7), (86, true, 7), (92, true, 10), (117, true, 2), (122, true, 10), (128, true, 5), (142, true, 5), (156, true, 5), (160, true, 7), (170, true, 15), (180, true, 5), (205, true, 2), (244, true, 4), (248, true, 9), (258, true, 7), (303, true, 2), (305, true, 4), (313, true, 5), (319, true, 1), (324, true, 3), (332, true, 3), (349, true, 3), (373, true, 7), (380, true, 9), (393, true, 10), (403, true, 1), (411, true, 3), (423, true, 3), (662, true, 10), (663, true, 15), (664, true, 15), (665, true, 10), (666, true, 12), (696, true, 2), (803, true, 5), (820, true, 2), (821, true, 7), (822, true, 5), (832, true, 2), (833, true, 3), (834, true, 1), (835, true, 3), (836, true, 3), (839, true, 3), (842, true, 5), (843, true, 7), (844, true, 8), (845, true, 1), (846, true, 3), (847, true, 3), (874, true, 2), (877, true, 5), (878, true, 3), (975, true, 2), (976, true, 3), (2379, false, 40), (2380, true, 10), (2381, true, 7), (2382, true, 2), (2383, false, 26), (2384, false, 55), (2385, false, 49)]
    [(1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1257, false, 2), (1260, false, 5), (1262, false, 5), (1268, false, 5), (1270, false, 3), (1284, false, 5), (1288, false, 3), (1300, false, 2), (1316, false, 5), (1317, false, 3), (1318, false, 2), (1348, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 8), (21, true, 4), (36, true, 6), (46, true, 6), (47, true, 5), (91, true, 1), (97, true, 1), (123, true, 1), (129, true, 1), (152, true, 6), (168, true, 1), (179, true, 1), (195, true, 6), (203, true, 6), (205, true, 1), (209, true, 3), (210, true, 2), (211, true, 1), (213, true, 6), (215, true, 6), (220, true, 1), (241, true, 6), (244, true, 1), (248, true, 1), (258, true, 1), (264, true, 1), (267, true, 1), (275, true, 1), (298, true, 6), (303, true, 1), (305, true, 1), (317, true, 1), (321, true, 1), (328, true, 1), (332, true, 1), (345, true, 5), (346, true, 1), (357, true, 6), (368, true, 12), (373, true, 1), (380, true, 7), (395, true, 1), (407, true, 1), (410, true, 1), (423, true, 7), (478, true, 3), (662, true, 8), (663, true, 8), (664, true, 2), (665, true, 8), (666, true, 8), (667, true, 6), (669, true, 1), (696, true, 1), (2379, false, 4), (2380, true, 1), (2381, true, 1), (2382, true, 6), (2383, false, 34), (2384, false, 4), (2385, true, 6)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 16), (21, true, 22), (25, true, 10), (36, true, 10), (39, true, 12), (98, true, 20), (102, true, 2), (122, true, 2), (128, true, 20), (142, true, 2), (153, true, 2), (168, true, 2), (174, true, 2), (181, true, 22), (188, true, 2), (195, true, 2), (203, true, 2), (205, true, 2), (210, true, 2), (213, true, 2), (216, true, 2), (234, true, 2), (241, true, 4), (248, true, 2), (262, true, 6), (269, true, 14), (276, true, 8), (298, true, 2), (301, true, 2), (305, true, 2), (313, true, 2), (319, true, 2), (321, true, 4), (324, true, 14), (332, true, 6), (345, true, 2), (349, true, 2), (357, true, 4), (368, true, 6), (377, true, 2), (380, true, 4), (393, true, 2), (402, true, 8), (413, true, 16), (424, true, 10), (478, true, 1), (662, true, 22), (663, true, 24), (664, true, 14), (665, true, 14), (666, true, 22), (667, true, 2), (803, true, 6), (810, true, 2), (818, true, 2), (819, true, 2), (821, true, 2), (823, true, 6), (824, true, 14), (825, true, 8), (831, true, 2), (832, true, 2), (833, true, 2), (834, true, 6), (835, true, 14), (836, true, 6), (839, true, 2), (840, true, 2), (841, true, 2), (842, true, 2), (843, true, 2), (844, true, 2), (845, true, 8), (846, true, 16), (847, true, 8), (850, true, 6), (851, true, 6), (895, true, 2), (957, true, 2), (958, true, 6), (2379, false, 8), (2380, true, 4), (2381, true, 8), (2382, true, 4), (2383, false, 44), (2384, true, 4), (2385, false, 108), (2386, false, 42)]
    [(1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1260, false, 6), (1262, false, 6), (1268, false, 6), (1270, false, 4), (1284, false, 6), (1285, false, 4), (1316, false, 6), (1317, false, 6), (1348, false, 4), (1349, false, 4)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 8), (21, true, 4), (36, true, 6), (47, true, 5), (91, true, 1), (98, true, 1), (123, true, 1), (129, true, 1), (153, true, 6), (168, true, 1), (179, true, 1), (195, true, 6), (203, true, 6), (205, true, 1), (209, true, 3), (210, true, 2), (211, true, 1), (213, true, 6), (215, true, 6), (220, true, 1), (241, true, 6), (246, true, 1), (248, true, 1), (256, true, 1), (262, true, 1), (267, true, 1), (276, true, 1), (298, true, 6), (303, true, 1), (305, true, 1), (317, true, 1), (321, true, 1), (328, true, 1), (332, true, 1), (345, true, 4), (346, true, 2), (357, true, 6), (368, true, 12), (377, true, 1), (380, true, 7), (392, true, 1), (402, true, 1), (413, true, 1), (424, true, 7), (478, true, 3), (662, true, 8), (663, true, 8), (664, true, 8), (665, true, 2), (666, true, 8), (667, true, 6), (669, true, 1), (696, true, 1), (2379, false, 4), (2380, true, 1), (2381, true, 1), (2382, true, 6), (2383, false, 26), (2384, true, 6), (2385, false, 6), (2386, true, 6)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 8), (21, true, 2), (36, true, 6), (47, true, 6), (91, true, 2), (122, true, 2), (152, true, 6), (168, true, 2), (195, true, 6), (203, true, 6), (205, true, 2), (209, true, 4), (210, true, 2), (213, true, 6), (215, true, 6), (241, true, 6), (246, true, 2), (248, true, 2), (256, true, 2), (298, true, 6), (303, true, 2), (305, true, 2), (313, true, 2), (345, true, 2), (346, true, 4), (357, true, 6), (368, true, 12), (377, true, 2), (380, true, 8), (393, true, 2), (423, true, 6), (478, true, 3), (662, true, 8), (663, true, 8), (664, true, 2), (665, true, 8), (666, true, 8), (667, true, 6), (696, true, 2), (2379, false, 8), (2380, true, 2), (2381, true, 2), (2382, true, 6), (2383, false, 30), (2384, true, 6), (2385, true, 6)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 10), (21, true, 2), (34, true, 6), (35, true, 4), (36, true, 6), (46, true, 8), (47, true, 6), (66, true, 12), (69, true, 12), (86, true, 2), (92, true, 2), (117, true, 2), (122, true, 2), (160, true, 2), (170, true, 2), (195, true, 12), (203, true, 12), (205, true, 2), (208, true, 6), (210, true, 26), (213, true, 12), (214, true, 4), (216, true, 22), (248, true, 2), (258, true, 2), (305, true, 2), (314, true, 2), (370, true, 4), (371, true, 2), (380, true, 8), (395, true, 8), (412, true, 6), (425, true, 2), (429, true, 4), (438, true, 3), (662, true, 8), (663, true, 8), (664, true, 8), (665, true, 8), (666, true, 10), (667, true, 6), (694, true, 2), (695, true, 2), (2379, false, 14), (2382, true, 8), (2383, true, 8), (2384, false, 16), (2385, false, 62)]
    [(102, false, 6), (108, false, 6), (116, false, 6)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 6), (36, true, 2), (46, true, 2), (50, true, 2), (66, true, 4), (69, true, 4), (92, true, 4), (122, true, 2), (123, true, 2), (170, true, 4), (195, true, 4), (203, true, 4), (205, true, 4), (208, true, 2), (211, true, 8), (213, true, 4), (215, true, 2), (216, true, 4), (245, true, 4), (248, true, 4), (258, true, 4), (302, true, 4), (309, true, 4), (316, true, 4), (371, true, 2), (373, true, 4), (384, true, 6), (395, true, 6), (410, true, 2), (425, true, 2), (438, true, 1), (662, true, 6), (663, true, 6), (664, true, 6), (665, true, 6), (666, true, 6), (667, true, 2), (696, true, 4), (2379, false, 6), (2381, true, 2), (2382, true, 2), (2383, true, 2), (2384, false, 30), (2386, false, 26)]
    [(102, false, 2), (108, false, 2), (116, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (21, true, 2), (36, true, 2), (46, true, 2), (88, true, 2), (92, true, 2), (122, true, 2), (128, true, 2), (142, true, 2), (156, true, 2), (163, true, 2), (170, true, 4), (180, true, 2), (205, true, 1), (244, true, 2), (251, true, 3), (258, true, 2), (303, true, 1), (305, true, 1), (313, true, 1), (324, true, 1), (349, true, 1), (373, true, 3), (384, true, 3), (395, true, 3), (411, true, 1), (662, true, 2), (663, true, 4), (664, true, 4), (665, true, 2), (666, true, 2), (696, true, 1), (803, true, 1), (820, true, 1), (821, true, 2), (822, true, 1), (835, true, 1), (839, true, 1), (842, true, 2), (843, true, 2), (844, true, 2), (846, true, 1), (877, true, 1), (975, true, 1), (976, true, 1), (2379, false, 2), (2380, true, 2), (2381, true, 2), (2382, true, 1), (2384, false, 30), (2385, true, 3), (2386, true, 1), (2387, false, 12)]
    [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1272, false, 1), (1284, false, 1), (1288, false, 1), (1300, false, 1), (1304, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

