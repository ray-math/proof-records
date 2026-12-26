import ProofLab.Erdos1011S8EqL5127RowsEq
import ProofLab.Erdos1011S8EqLeaf

/- 자동 생성 (s8eq_leaf_emit.py): l5_127 잎 8개 (파트 6). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 8), (21, true, 1), (36, true, 6), (46, true, 6), (47, true, 5), (92, true, 1), (97, true, 1), (123, true, 1), (129, true, 1), (154, true, 6), (170, true, 1), (179, true, 1), (195, true, 6), (203, true, 6), (206, true, 2), (209, true, 6), (213, true, 6), (215, true, 3), (216, true, 1), (217, true, 2), (229, true, 1), (239, true, 6), (244, true, 2), (250, true, 2), (258, true, 2), (267, true, 1), (288, true, 1), (296, true, 6), (303, true, 2), (307, true, 2), (317, true, 2), (328, true, 1), (343, true, 6), (348, true, 1), (357, true, 6), (365, true, 12), (373, true, 2), (384, true, 8), (395, true, 2), (410, true, 1), (428, true, 6), (478, true, 3), (662, true, 8), (663, true, 8), (664, true, 8), (665, true, 8), (666, true, 2), (667, true, 6), (670, true, 1), (696, true, 1), (2379, true, 6), (2380, true, 4), (2381, false, 18), (2382, false, 30), (2384, true, 6)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 12), (21, true, 31), (25, true, 6), (36, true, 85), (46, true, 85), (47, true, 85), (66, true, 12), (69, true, 12), (88, true, 37), (92, true, 54), (119, true, 37), (123, true, 54), (163, true, 37), (170, true, 54), (195, true, 12), (203, true, 12), (210, true, 18), (213, true, 12), (216, true, 18), (229, true, 1), (244, true, 43), (251, true, 43), (258, true, 49), (267, true, 1), (286, true, 1), (301, true, 43), (308, true, 43), (315, true, 49), (324, true, 1), (349, true, 1), (371, true, 6), (374, true, 43), (384, true, 49), (396, true, 55), (410, true, 4), (411, true, 3), (428, true, 6), (438, true, 3), (662, true, 12), (663, true, 12), (664, true, 97), (665, true, 97), (666, true, 97), (667, true, 6), (803, true, 42), (817, true, 1), (820, true, 43), (821, true, 43), (822, true, 49), (824, true, 1), (828, true, 1), (831, true, 43), (832, true, 43), (833, true, 49), (835, true, 1), (839, true, 1), (842, true, 43), (843, true, 43), (844, true, 49), (846, true, 1), (877, true, 6), (927, true, 6), (955, true, 42), (981, true, 37), (2379, true, 54), (2380, true, 6), (2381, false, 445), (2382, true, 49), (2383, false, 403)]
    [(102, false, 6), (108, false, 6), (116, false, 6), (1252, false, 42), (1253, false, 42), (1254, false, 42), (1256, false, 42), (1260, false, 42), (1261, false, 36), (1262, false, 42), (1268, false, 42), (1270, false, 5), (1272, false, 36), (1284, false, 42), (1288, false, 42), (1300, false, 36), (1304, false, 36), (1316, false, 42), (1320, false, 42), (1332, false, 36), (1336, false, 36), (1348, false, 42), (1352, false, 42), (1364, false, 36), (1368, false, 36)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 50), (36, true, 30), (46, true, 30), (54, true, 30), (66, true, 48), (69, true, 48), (97, true, 20), (128, true, 20), (154, true, 6), (179, true, 10), (180, true, 10), (195, true, 54), (203, true, 54), (208, true, 33), (209, true, 35), (210, true, 47), (211, true, 29), (213, true, 54), (214, true, 18), (217, true, 96), (221, true, 20), (241, true, 6), (263, true, 20), (270, true, 20), (277, true, 20), (298, true, 6), (320, true, 20), (327, true, 20), (334, true, 20), (345, true, 6), (357, true, 6), (368, true, 12), (370, true, 24), (384, true, 30), (395, true, 24), (404, true, 20), (415, true, 44), (426, true, 50), (438, true, 12), (478, true, 3), (662, true, 50), (663, true, 50), (664, true, 50), (665, true, 50), (666, true, 44), (667, true, 30), (669, true, 20), (2379, true, 30), (2381, false, 54), (2382, true, 30), (2383, true, 30), (2384, false, 386)]
    [(102, false, 24), (108, false, 24), (116, false, 24)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (25, true, 2), (35, true, 2), (36, true, 2), (46, true, 2), (66, true, 4), (69, true, 4), (195, true, 4), (203, true, 4), (208, true, 2), (210, true, 8), (213, true, 4), (214, true, 2), (216, true, 8), (370, true, 2), (384, true, 2), (395, true, 2), (410, true, 2), (425, true, 2), (438, true, 1), (662, true, 2), (663, true, 2), (664, true, 2), (665, true, 2), (666, true, 2), (667, true, 2), (2379, true, 2), (2381, false, 4), (2382, true, 2), (2383, true, 2), (2385, false, 18)]
    [(102, false, 2), (108, false, 2), (116, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 22), (21, true, 22), (36, true, 30), (39, true, 2), (46, true, 30), (88, true, 16), (91, true, 32), (97, true, 4), (122, true, 20), (128, true, 32), (142, true, 28), (150, true, 2), (156, true, 16), (163, true, 16), (168, true, 48), (179, true, 32), (195, true, 2), (203, true, 2), (211, true, 2), (213, true, 2), (216, true, 2), (242, true, 2), (244, true, 32), (251, true, 32), (258, true, 32), (267, true, 4), (299, true, 2), (303, true, 4), (310, true, 4), (313, true, 4), (324, true, 16), (346, true, 2), (349, true, 12), (360, true, 2), (371, true, 4), (373, true, 32), (384, true, 34), (393, true, 32), (410, true, 16), (425, true, 2), (478, true, 1), (662, true, 20), (663, true, 50), (664, true, 54), (665, true, 26), (666, true, 26), (667, true, 2), (803, true, 16), (820, true, 32), (821, true, 32), (822, true, 32), (824, true, 4), (831, true, 4), (832, true, 4), (833, true, 4), (835, true, 16), (839, true, 12), (842, true, 32), (843, true, 32), (844, true, 32), (846, true, 16), (850, true, 4), (877, true, 16), (928, true, 4), (949, true, 12), (975, true, 16), (2379, true, 18), (2380, true, 22), (2381, false, 238), (2382, true, 18), (2383, true, 14), (2384, true, 20), (2385, true, 34), (2386, false, 134), (2387, false, 142)]
    [(1252, false, 16), (1253, false, 16), (1254, false, 16), (1256, false, 16), (1260, false, 16), (1262, false, 16), (1268, false, 16), (1272, false, 12), (1284, false, 16), (1288, false, 16), (1300, false, 12), (1304, false, 12), (1316, false, 16), (1317, false, 12), (1318, false, 16), (1320, false, 4), (1348, false, 4), (1352, false, 4)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (23, true, 2), (36, true, 2), (46, true, 2), (151, true, 2), (195, true, 2), (203, true, 2), (209, true, 2), (213, true, 2), (215, true, 2), (241, true, 2), (298, true, 2), (346, true, 2), (357, true, 2), (368, true, 4), (388, true, 2), (425, true, 2), (478, true, 1), (662, true, 2), (665, true, 2), (666, true, 2), (667, true, 2), (2379, true, 2), (2382, true, 2), (2383, true, 2), (2387, true, 2), (2388, false, 8)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf54 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 120), (21, true, 126), (36, true, 164), (46, true, 120), (97, true, 44), (129, true, 44), (151, true, 24), (179, true, 44), (195, true, 90), (203, true, 90), (209, true, 38), (211, true, 52), (213, true, 90), (215, true, 90), (242, true, 24), (267, true, 22), (299, true, 24), (326, true, 22), (345, true, 24), (359, true, 24), (370, true, 48), (371, true, 96), (384, true, 54), (410, true, 22), (425, true, 54), (662, true, 164), (663, true, 140), (664, true, 120), (665, true, 120), (666, true, 164), (667, true, 120), (803, true, 22), (824, true, 22), (835, true, 22), (846, true, 22), (958, true, 22), (959, true, 22), (1144, true, 30), (1148, true, 30), (1156, true, 30), (1698, true, 30), (1700, true, 30), (1704, true, 30), (1835, false, 30), (2066, false, 120), (2104, true, 120), (2110, true, 120), (2116, true, 120), (2122, true, 120), (2128, true, 120), (2134, true, 120), (2140, true, 120), (2146, true, 120), (2152, true, 120), (2158, true, 120), (2164, true, 120), (2170, true, 120), (2176, true, 120), (2182, true, 120), (2188, true, 120), (2194, true, 120), (2200, true, 120), (2206, true, 120), (2212, true, 120), (2218, true, 120), (2224, true, 120), (2230, true, 120), (2236, true, 120), (2242, true, 120), (2248, true, 120), (2254, true, 120), (2260, true, 120), (2266, true, 120), (2272, true, 120), (2278, true, 120), (2284, true, 120), (2290, true, 120), (2296, true, 120), (2302, true, 120), (2308, true, 120), (2314, true, 120), (2320, true, 120), (2326, true, 120), (2332, true, 120), (2338, true, 120), (2344, true, 120), (2350, true, 120), (2356, true, 120), (2362, true, 120), (2365, false, 120), (2366, false, 120), (2367, false, 10440), (2369, true, 60), (2374, true, 24), (2375, true, 21), (2379, true, 120), (2380, true, 30), (2381, false, 54), (2382, true, 120), (2383, true, 120), (2384, true, 52), (2385, true, 52), (2386, false, 12), (2387, true, 120), (2388, true, 142)]
    [(1252, false, 22), (1253, false, 22), (1254, false, 22), (1256, false, 22), (1260, false, 22), (1262, false, 22), (1268, false, 22), (1270, false, 22), (1272, false, 22), (1284, false, 22), (1285, false, 22), (1316, false, 22), (1317, false, 22), (1348, false, 22), (1349, false, 22), (2661, false, 90), (2662, false, 30), (2664, false, 90), (2665, false, 60), (2668, true, 30), (2669, false, 60), (2676, true, 30), (2680, false, 60), (2692, false, 90), (2693, false, 60), (2694, false, 120), (2696, false, 60), (2697, false, 30), (2700, false, 60), (2701, false, 30), (2702, false, 90), (2708, false, 60), (2710, false, 90), (2712, false, 30), (2724, false, 90), (2725, false, 60), (2726, false, 120), (2728, false, 60), (2729, false, 30), (2732, false, 60), (2733, false, 30), (2734, false, 90), (2740, false, 60), (2742, false, 90), (2744, false, 30), (2756, false, 60), (2757, false, 30), (2758, false, 90), (2760, false, 30), (2764, false, 30), (2766, false, 60), (2772, false, 30), (2774, false, 60), (2789, false, 60), (2792, false, 60), (2793, false, 30), (2796, true, 60), (2797, false, 30), (2798, true, 30), (2804, true, 60), (2806, true, 30), (2808, false, 30), (2820, false, 60), (2821, false, 30), (2822, false, 90), (2824, false, 30), (2828, false, 30), (2830, false, 60), (2836, false, 30), (2838, false, 60), (2852, false, 60), (2853, false, 30), (2854, false, 90), (2856, false, 30), (2860, false, 30), (2862, false, 60), (2868, false, 30), (2870, false, 60), (2884, false, 30), (2886, false, 60), (2894, false, 30), (2902, false, 30), (2917, false, 120), (2918, false, 120), (2920, false, 120), (2921, false, 120), (2924, false, 120), (2925, false, 120), (2926, false, 120), (2932, false, 120), (2934, false, 120), (2936, false, 120), (2948, false, 120), (2949, false, 120), (2950, false, 120), (2952, false, 120), (2953, false, 120), (2956, false, 120), (2957, false, 120), (2958, false, 120), (2964, false, 120), (2966, false, 120), (2968, false, 120), (2980, false, 120), (2981, false, 120), (2982, false, 120), (2984, false, 120), (2985, false, 120), (2988, false, 120), (2989, false, 120), (2990, false, 120), (2996, false, 120), (2998, false, 120), (3000, false, 120), (3012, false, 120), (3013, false, 120), (3014, false, 120), (3016, false, 120), (3020, false, 120), (3021, false, 120), (3022, false, 120), (3028, false, 120), (3030, false, 120), (3032, false, 120)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127_leaf55 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL5127Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL5127Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (4, true, 2), (36, true, 2), (46, true, 2), (150, true, 2), (195, true, 2), (203, true, 2), (209, true, 2), (213, true, 2), (215, true, 2), (241, true, 2), (299, true, 2), (345, true, 2), (357, true, 2), (368, true, 4), (384, true, 2), (425, true, 2), (478, true, 1), (664, true, 2), (665, true, 2), (666, true, 2), (667, true, 2), (2379, true, 2), (2381, false, 2), (2382, true, 2), (2383, true, 2), (2386, true, 2), (2387, false, 6)]
    [] (by decide +kernel) x
    hrows hbounds hidx

