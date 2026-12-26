import ProofLab.Erdos1011S8EqL7255RowsEq
import ProofLab.Erdos1011S8EqLeaf

/- 자동 생성 (s8eq_leaf_emit.py): l7_255 잎 8개 (파트 0). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 21), (21, true, 17), (24, true, 4), (33, true, 18), (36, true, 6), (46, true, 17), (52, true, 19), (66, true, 2), (82, true, 2), (87, true, 2), (90, true, 2), (93, true, 4), (97, true, 3), (101, true, 2), (105, true, 2), (108, true, 3), (113, true, 4), (134, true, 2), (139, true, 1), (148, true, 18), (159, true, 2), (165, true, 5), (173, true, 2), (175, true, 1), (178, true, 6), (186, true, 1), (189, true, 6), (197, true, 1), (204, true, 16), (212, true, 4), (213, true, 5), (214, true, 6), (217, true, 16), (227, true, 19), (239, true, 1), (267, true, 1), (472, true, 6), (473, true, 18), (475, true, 20), (476, true, 5), (477, true, 2), (490, true, 15), (493, true, 1), (495, true, 3), (540, true, 2), (1388, false, 21), (1389, false, 39), (1390, false, 57)]
    [(102, false, 1), (108, false, 1), (132, false, 1), (164, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 177), (21, true, 177), (30, true, 176), (36, true, 1), (46, true, 176), (52, true, 176), (69, true, 1), (77, true, 1), (87, true, 1), (93, true, 1), (105, true, 1), (109, true, 1), (134, true, 58), (148, true, 117), (158, true, 1), (165, true, 58), (170, true, 1), (173, true, 1), (178, true, 59), (186, true, 1), (188, true, 60), (197, true, 1), (205, true, 117), (213, true, 1), (214, true, 59), (218, true, 117), (227, true, 117), (235, true, 1), (472, true, 1), (473, true, 118), (475, true, 119), (476, true, 60), (477, true, 1), (481, true, 1), (490, true, 60), (492, true, 1), (557, true, 1), (563, true, 1), (573, true, 1), (587, true, 1), (589, true, 1), (610, true, 57), (618, true, 57), (621, true, 1), (626, true, 57), (631, true, 1), (632, true, 57), (635, true, 1), (636, true, 57), (642, true, 57), (648, true, 57), (652, true, 57), (653, true, 1), (810, false, 57), (814, false, 57), (919, true, 1), (922, true, 1), (927, true, 1), (934, true, 1), (935, true, 1), (951, true, 1), (956, true, 1), (958, true, 1), (967, true, 1), (1290, false, 1), (1310, false, 1), (1350, false, 1), (1375, false, 1), (1376, false, 57), (1378, true, 1), (1388, false, 118), (1389, false, 409), (1390, true, 2), (1391, false, 117), (1392, false, 235)]
    [(2664, false, 1), (2728, false, 1), (2788, false, 2), (2789, false, 1), (2790, false, 2), (2792, false, 1), (2796, false, 1), (2798, false, 1), (2804, false, 1), (2806, false, 1), (2820, false, 1), (2822, false, 1), (2852, false, 1), (2854, false, 1), (2917, false, 1), (2918, false, 1), (2920, false, 1), (2921, false, 1), (2924, false, 1), (2925, false, 1), (2926, false, 1), (2932, false, 1), (2933, false, 1), (2934, false, 1), (2936, false, 1), (2937, false, 1), (2948, false, 1), (2949, false, 1), (2950, false, 1), (2952, false, 1), (2953, false, 1), (2956, false, 1), (2957, false, 1), (2958, false, 1), (2980, false, 1), (2982, false, 1), (2984, false, 1), (2988, false, 1), (2990, false, 1), (2996, false, 1), (2998, false, 1), (3000, false, 1), (3044, false, 1), (3045, false, 1), (3046, false, 1), (3048, false, 1), (3049, false, 1), (3052, false, 1), (3053, false, 1), (3054, false, 1), (3060, false, 1), (3061, false, 1), (3062, false, 1), (3064, false, 1), (3076, false, 1), (3077, false, 1), (3078, false, 1), (3081, false, 1), (3084, false, 1), (3085, false, 1), (3086, false, 1), (3108, false, 1), (3110, false, 1), (3112, false, 1), (3118, false, 1), (3124, false, 1), (3126, false, 1), (3128, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 4), (3, true, 1), (21, true, 1), (36, true, 3), (46, true, 4), (52, true, 1), (134, true, 3), (148, true, 1), (165, true, 3), (173, true, 3), (180, true, 3), (189, true, 3), (206, true, 1), (214, true, 1), (221, true, 1), (227, true, 1), (472, true, 3), (473, true, 1), (475, true, 1), (490, true, 1), (497, true, 3), (1388, false, 7), (1389, false, 2), (1390, true, 3), (1391, false, 3), (1392, true, 3), (1393, false, 6)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 1), (36, true, 1), (46, true, 1), (55, true, 1), (134, true, 1), (165, true, 1), (175, true, 1), (178, true, 1), (193, true, 1), (472, true, 1), (497, true, 1), (1388, false, 2), (1390, true, 1), (1391, false, 1), (1392, true, 1), (1395, false, 3)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 19664), (3, true, 112), (21, true, 13224), (36, true, 19665), (38, true, 13224), (46, true, 6555), (52, true, 114), (61, true, 1), (76, true, 1), (82, true, 1), (87, true, 114), (93, true, 13110), (97, true, 1), (118, true, 1), (134, true, 19494), (148, true, 13053), (157, true, 114), (165, true, 6441), (178, true, 6555), (185, true, 57), (189, true, 19551), (199, true, 57), (208, true, 13053), (225, true, 6555), (227, true, 13054), (235, true, 13167), (472, true, 19550), (473, true, 171), (475, true, 171), (476, true, 171), (477, true, 114), (483, true, 6555), (547, true, 1), (563, true, 1), (569, true, 1), (573, true, 114), (578, true, 6555), (579, true, 1), (595, true, 1), (610, true, 12939), (618, true, 6498), (621, true, 114), (626, true, 6441), (631, true, 114), (632, true, 6441), (634, true, 57), (636, true, 12996), (638, true, 57), (644, true, 6498), (651, true, 1), (652, true, 6498), (653, true, 114), (654, true, 6498), (792, false, 57), (796, false, 6498), (824, false, 6441), (914, true, 1), (922, true, 1), (925, true, 1), (927, true, 114), (930, true, 1), (938, true, 1), (951, true, 114), (956, true, 114), (966, true, 1), (967, true, 114), (1290, false, 114), (1305, false, 1), (1310, false, 113), (1360, false, 114), (1375, false, 114), (1376, false, 6498), (1378, true, 113), (1379, true, 114), (1388, false, 45769), (1389, false, 25993), (1390, true, 19665), (1391, false, 19380), (1392, true, 6555), (1393, true, 114), (1394, false, 39331), (1395, true, 13167)]
    [(2664, false, 113), (2676, false, 114), (2678, false, 114), (2680, false, 113), (2728, false, 113), (2788, false, 228), (2789, false, 114), (2790, false, 227), (2792, false, 114), (2796, false, 228), (2797, false, 114), (2798, false, 227), (2804, false, 114), (2806, false, 113), (2820, false, 114), (2822, false, 113), (2828, false, 114), (2830, false, 113), (2852, false, 114), (2854, false, 113), (2860, false, 114), (2862, false, 113), (2917, false, 114), (2918, false, 114), (2920, false, 114), (2921, false, 114), (2924, false, 114), (2925, false, 114), (2926, false, 114), (2932, false, 114), (2933, false, 114), (2934, false, 114), (2936, false, 114), (2937, false, 114), (2948, false, 114), (2949, false, 114), (2950, false, 114), (2952, false, 114), (2953, false, 114), (2956, false, 114), (2957, false, 114), (2958, false, 114), (2980, false, 114), (2982, false, 114), (2984, false, 114), (2988, false, 114), (2990, false, 114), (2996, false, 114), (2998, false, 114), (3000, false, 114), (3044, false, 114), (3045, false, 114), (3046, false, 114), (3048, false, 114), (3049, false, 114), (3052, false, 114), (3053, false, 114), (3054, false, 114), (3060, false, 114), (3061, false, 114), (3062, false, 114), (3064, false, 114), (3076, false, 114), (3077, false, 114), (3078, false, 113), (3080, false, 1), (3081, false, 114), (3084, false, 114), (3085, false, 114), (3086, false, 114), (3108, false, 114), (3110, false, 114), (3112, false, 114), (3116, false, 114), (3118, false, 114), (3126, false, 114), (3128, false, 114)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 1), (21, true, 4), (30, true, 4), (36, true, 3), (46, true, 4), (52, true, 4), (87, true, 3), (134, true, 3), (148, true, 1), (165, true, 3), (178, true, 3), (188, true, 3), (206, true, 1), (214, true, 1), (221, true, 1), (227, true, 1), (473, true, 1), (475, true, 4), (476, true, 3), (490, true, 1), (540, true, 3), (1388, false, 9), (1389, false, 6), (1391, false, 6), (1394, true, 3)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 63), (21, true, 63), (30, true, 58), (36, true, 4), (46, true, 59), (52, true, 60), (55, true, 58), (82, true, 1), (90, true, 1), (93, true, 3), (97, true, 1), (101, true, 1), (105, true, 1), (109, true, 1), (118, true, 1), (136, true, 1), (148, true, 1), (158, true, 1), (165, true, 58), (171, true, 3), (173, true, 1), (175, true, 57), (182, true, 59), (186, true, 3), (193, true, 62), (200, true, 3), (205, true, 1), (212, true, 1), (219, true, 1), (227, true, 1), (239, true, 1), (472, true, 4), (473, true, 4), (475, true, 5), (476, true, 62), (477, true, 1), (481, true, 3), (490, true, 1), (492, true, 1), (569, true, 1), (575, true, 1), (579, true, 1), (583, true, 1), (587, true, 1), (589, true, 1), (595, true, 1), (621, true, 1), (626, true, 57), (630, true, 57), (631, true, 1), (632, true, 57), (635, true, 1), (636, true, 57), (653, true, 1), (814, false, 57), (925, true, 1), (928, true, 1), (930, true, 1), (932, true, 1), (934, true, 1), (935, true, 1), (938, true, 1), (951, true, 1), (956, true, 1), (958, true, 1), (967, true, 1), (1260, false, 1), (1290, false, 2), (1292, true, 1), (1294, true, 1), (1375, false, 1), (1376, false, 113), (1378, true, 1), (1388, false, 60), (1389, false, 59), (1390, true, 3), (1391, true, 1), (1392, false, 244)]
    [(2661, false, 2), (2664, false, 1), (2665, false, 1), (2669, false, 1), (2676, false, 1), (2677, false, 1), (2678, false, 1), (2692, true, 1), (2693, false, 1), (2724, true, 1), (2788, false, 2), (2789, false, 1), (2790, false, 2), (2792, false, 1), (2796, false, 1), (2798, false, 1), (2804, false, 1), (2806, false, 1), (2820, false, 1), (2822, false, 1), (2852, false, 1), (2854, false, 1), (2917, false, 1), (2918, false, 1), (2920, false, 1), (2921, false, 1), (2924, false, 1), (2925, false, 1), (2926, false, 1), (2932, false, 1), (2933, false, 1), (2934, false, 1), (2936, false, 1), (2937, false, 1), (2948, false, 1), (2949, false, 1), (2950, false, 1), (2952, false, 1), (2953, false, 1), (2956, false, 1), (2957, false, 1), (2958, false, 1), (2980, false, 1), (2982, false, 1), (2984, false, 1), (2988, false, 1), (2990, false, 1), (2996, false, 1), (2998, false, 1), (3000, false, 1), (3044, false, 1), (3045, false, 1), (3046, false, 1), (3048, false, 1), (3049, false, 1), (3052, false, 1), (3054, false, 1), (3060, false, 1), (3061, false, 1), (3062, false, 1), (3064, false, 1), (3076, false, 1), (3077, false, 1), (3078, false, 1), (3080, false, 1), (3081, false, 1), (3084, false, 1), (3085, false, 1), (3086, false, 1), (3108, false, 1), (3110, false, 1), (3112, false, 1), (3116, false, 1), (3118, false, 1), (3124, false, 1), (3126, false, 1), (3128, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (21, true, 2), (23, true, 2), (46, true, 2), (52, true, 2), (136, true, 1), (148, true, 1), (165, true, 1), (173, true, 1), (180, true, 1), (189, true, 1), (206, true, 1), (213, true, 1), (220, true, 1), (227, true, 1), (473, true, 1), (475, true, 1), (476, true, 1), (490, true, 1), (492, true, 1), (1388, false, 2), (1389, false, 2), (1393, false, 4), (1394, false, 3)]
    [] (by decide +kernel) x
    hrows hbounds hidx

