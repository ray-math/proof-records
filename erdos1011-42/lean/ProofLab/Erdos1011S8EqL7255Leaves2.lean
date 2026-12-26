import ProofLab.Erdos1011S8EqL7255RowsEq
import ProofLab.Erdos1011S8EqLeaf

/- 자동 생성 (s8eq_leaf_emit.py): l7_255 잎 8개 (파트 2). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 15), (3, true, 24), (21, true, 24), (36, true, 24), (46, true, 27), (51, true, 11), (52, true, 27), (55, true, 12), (87, true, 12), (134, true, 12), (139, true, 3), (158, true, 12), (165, true, 12), (170, true, 3), (178, true, 12), (189, true, 12), (197, true, 3), (212, true, 1), (213, true, 1), (214, true, 1), (218, true, 3), (288, true, 6), (472, true, 12), (473, true, 3), (475, true, 27), (476, true, 24), (477, true, 12), (505, true, 3), (540, true, 12), (1388, false, 60), (1389, true, 15), (1390, true, 15), (1391, true, 12), (1392, true, 24)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 1307), (21, true, 1312), (24, true, 31), (33, true, 1285), (36, true, 1283), (46, true, 1333), (52, true, 64), (66, true, 22), (75, true, 22), (82, true, 22), (97, true, 22), (101, true, 22), (105, true, 22), (108, true, 48), (114, true, 1274), (134, true, 16), (139, true, 4), (148, true, 22), (159, true, 22), (167, true, 11), (170, true, 9), (173, true, 11), (180, true, 11), (186, true, 5), (188, true, 10), (193, true, 6), (197, true, 9), (204, true, 1296), (213, true, 22), (214, true, 20), (217, true, 1322), (228, true, 1318), (239, true, 22), (472, true, 1296), (473, true, 1318), (475, true, 1327), (476, true, 1316), (477, true, 22), (478, true, 20), (490, true, 22), (492, true, 11), (522, true, 4), (537, true, 5), (553, true, 22), (563, true, 22), (569, true, 22), (579, true, 22), (583, true, 22), (587, true, 22), (589, true, 44), (594, true, 1254), (621, true, 22), (642, true, 1254), (647, true, 22), (648, true, 1254), (651, true, 22), (652, true, 1254), (653, true, 22), (786, false, 1254), (917, true, 22), (922, true, 22), (925, true, 22), (930, true, 22), (932, true, 22), (934, true, 22), (935, true, 44), (951, true, 22), (964, true, 22), (966, true, 22), (967, true, 22), (1290, false, 44), (1292, true, 22), (1294, true, 22), (1350, false, 22), (1375, false, 22), (1376, false, 2486), (1380, true, 22), (1388, true, 31), (1389, false, 6574)]
    [(2661, false, 22), (2662, true, 22), (2664, false, 22), (2669, false, 22), (2676, false, 22), (2693, false, 22), (2696, false, 22), (2701, false, 22), (2728, false, 22), (2740, false, 22), (2788, false, 44), (2789, false, 22), (2790, false, 22), (2792, false, 22), (2796, false, 22), (2804, false, 22), (2820, false, 44), (2821, false, 22), (2822, false, 22), (2824, false, 22), (2828, false, 22), (2852, false, 22), (2917, false, 22), (2918, false, 22), (2920, false, 22), (2921, false, 22), (2924, false, 22), (2925, false, 22), (2926, false, 22), (2932, false, 22), (2933, false, 22), (2934, false, 22), (2936, false, 22), (2937, false, 22), (2948, false, 22), (2949, false, 22), (2950, false, 22), (2952, false, 22), (2953, false, 22), (2956, false, 22), (2957, false, 22), (2958, false, 22), (2980, false, 22), (2982, false, 22), (2984, false, 22), (2988, false, 22), (2990, false, 22), (2996, false, 22), (2998, false, 22), (3000, false, 22), (3044, false, 22), (3045, false, 22), (3046, false, 22), (3048, false, 22), (3049, false, 22), (3052, false, 22), (3053, false, 22), (3054, false, 22), (3060, false, 22), (3061, false, 22), (3062, false, 22), (3064, false, 22), (3076, false, 22), (3077, false, 22), (3078, false, 22), (3080, false, 22), (3081, false, 22), (3084, false, 22), (3085, false, 22), (3086, false, 22), (3108, false, 22), (3110, false, 22), (3112, false, 22), (3118, false, 22), (3124, false, 22), (3126, false, 22), (3128, false, 22)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 22), (21, true, 22), (30, true, 22), (36, true, 6), (43, true, 6), (46, true, 22), (52, true, 22), (55, true, 18), (134, true, 6), (136, true, 6), (148, true, 4), (158, true, 6), (167, true, 12), (173, true, 12), (182, true, 12), (193, true, 12), (205, true, 4), (212, true, 4), (218, true, 2), (219, true, 2), (227, true, 4), (288, true, 3), (472, true, 6), (473, true, 4), (475, true, 10), (476, true, 18), (477, true, 6), (490, true, 4), (492, true, 12), (1388, true, 6), (1389, true, 6), (1390, false, 24), (1391, false, 12), (1392, false, 48)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (1, true, 2), (21, true, 6), (30, true, 2), (36, true, 8), (43, true, 8), (46, true, 2), (52, true, 8), (148, true, 6), (160, true, 2), (205, true, 6), (212, true, 2), (213, true, 2), (214, true, 2), (218, true, 6), (227, true, 6), (288, true, 1), (472, true, 2), (473, true, 8), (476, true, 2), (477, true, 2), (535, true, 6), (1388, true, 8), (1389, true, 2), (1390, false, 12), (1391, false, 6), (1392, true, 8), (1393, false, 10)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 3), (1, true, 3), (21, true, 1), (30, true, 1), (36, true, 4), (43, true, 4), (46, true, 2), (51, true, 1), (52, true, 4), (82, true, 1), (90, true, 1), (97, true, 1), (101, true, 1), (105, true, 1), (109, true, 1), (148, true, 1), (160, true, 3), (180, true, 1), (206, true, 1), (213, true, 1), (220, true, 1), (227, true, 1), (239, true, 1), (472, true, 3), (473, true, 4), (476, true, 3), (477, true, 3), (535, true, 1), (569, true, 1), (575, true, 1), (579, true, 1), (583, true, 1), (587, true, 1), (589, true, 1), (621, true, 1), (631, true, 1), (653, true, 1), (925, true, 1), (928, true, 1), (930, true, 1), (932, true, 1), (934, true, 1), (935, true, 1), (951, true, 1), (956, true, 1), (967, true, 1), (1290, false, 3), (1375, false, 3), (1376, false, 171), (1378, true, 1), (1379, true, 1), (1385, true, 1), (1388, true, 4), (1389, true, 2), (1391, false, 2), (1392, true, 4), (1393, true, 3)]
    [(2661, false, 2), (2664, false, 2), (2665, false, 1), (2669, false, 2), (2676, false, 2), (2677, false, 1), (2678, false, 2), (2680, false, 1), (2692, true, 1), (2693, false, 1), (2696, false, 1), (2701, false, 1), (2724, true, 1), (2728, false, 1), (2740, false, 1), (2742, false, 1), (2788, false, 2), (2789, false, 1), (2790, false, 2), (2792, false, 1), (2796, false, 2), (2797, false, 1), (2798, false, 2), (2804, false, 1), (2806, false, 1), (2820, false, 1), (2822, false, 1), (2828, false, 1), (2830, false, 1), (2852, false, 1), (2854, false, 1), (2860, false, 1), (2862, false, 1), (2917, false, 3), (2918, false, 3), (2920, false, 3), (2921, false, 3), (2924, false, 3), (2925, false, 3), (2926, false, 3), (2932, false, 3), (2933, false, 3), (2934, false, 3), (2936, false, 3), (2937, false, 3), (2948, false, 3), (2949, false, 3), (2950, false, 3), (2952, false, 3), (2953, false, 3), (2956, false, 3), (2957, false, 3), (2958, false, 3), (2980, false, 3), (2982, false, 3), (2984, false, 3), (2988, false, 3), (2990, false, 3), (2996, false, 3), (2998, false, 3), (3000, false, 3), (3044, false, 3), (3045, false, 3), (3046, false, 3), (3048, false, 3), (3049, false, 3), (3052, false, 3), (3053, false, 3), (3054, false, 3), (3060, false, 3), (3061, false, 3), (3062, false, 3), (3064, false, 3), (3076, false, 3), (3077, false, 3), (3078, false, 3), (3080, false, 3), (3081, false, 3), (3084, false, 3), (3085, false, 3), (3086, false, 3), (3108, false, 3), (3110, false, 3), (3112, false, 3), (3116, false, 3), (3118, false, 3), (3124, false, 3), (3126, false, 3), (3128, false, 3)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (21, true, 6), (30, true, 2), (36, true, 6), (38, true, 6), (46, true, 2), (52, true, 2), (55, true, 2), (134, true, 2), (136, true, 2), (160, true, 2), (171, true, 4), (186, true, 4), (193, true, 4), (197, true, 2), (200, true, 2), (288, true, 1), (472, true, 2), (473, true, 2), (475, true, 4), (476, true, 6), (477, true, 2), (534, true, 4), (1388, true, 6), (1389, true, 6), (1391, true, 2), (1392, false, 4), (1393, false, 14)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 7), (21, true, 16), (30, true, 7), (36, true, 15), (38, true, 15), (46, true, 7), (52, true, 7), (134, true, 3), (148, true, 7), (160, true, 6), (170, true, 3), (185, true, 3), (188, true, 3), (197, true, 1), (199, true, 2), (205, true, 1), (208, true, 6), (213, true, 1), (218, true, 1), (225, true, 6), (227, true, 7), (235, true, 6), (288, true, 3), (472, true, 6), (473, true, 13), (475, true, 4), (476, true, 9), (477, true, 6), (490, true, 1), (532, true, 6), (534, true, 3), (1388, true, 15), (1389, true, 15), (1390, false, 15), (1391, true, 6), (1392, false, 21), (1393, true, 12)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 67), (1, true, 30), (21, true, 37), (30, true, 64), (36, true, 36), (46, true, 64), (52, true, 67), (55, true, 27), (101, true, 12), (105, true, 12), (109, true, 12), (134, true, 3), (148, true, 28), (158, true, 36), (171, true, 3), (186, true, 3), (188, true, 3), (200, true, 3), (205, true, 28), (213, true, 28), (218, true, 8), (219, true, 12), (220, true, 8), (227, true, 28), (239, true, 12), (472, true, 36), (473, true, 28), (475, true, 64), (476, true, 39), (477, true, 36), (489, true, 3), (490, true, 28), (583, true, 12), (587, true, 12), (589, true, 12), (621, true, 12), (653, true, 12), (932, true, 12), (934, true, 12), (935, true, 12), (951, true, 12), (967, true, 12), (1290, false, 36), (1375, false, 36), (1376, false, 2052), (1378, true, 12), (1379, true, 12), (1380, true, 12), (1385, true, 12), (1388, true, 39), (1389, true, 24), (1390, false, 84), (1391, true, 39), (1392, true, 36)]
    [(2661, false, 24), (2664, false, 24), (2665, false, 12), (2669, false, 24), (2676, false, 24), (2677, false, 12), (2678, false, 24), (2680, false, 12), (2693, false, 24), (2696, false, 24), (2697, false, 12), (2701, false, 24), (2724, true, 12), (2728, false, 12), (2740, false, 12), (2742, false, 12), (2788, false, 24), (2789, false, 12), (2790, false, 24), (2792, false, 12), (2796, false, 24), (2797, false, 12), (2798, false, 24), (2804, false, 12), (2806, false, 12), (2820, false, 24), (2821, false, 12), (2822, false, 24), (2824, false, 12), (2828, false, 24), (2829, false, 12), (2830, false, 24), (2852, false, 12), (2854, false, 12), (2860, false, 12), (2862, false, 12), (2917, false, 36), (2918, false, 36), (2920, false, 36), (2921, false, 36), (2924, false, 36), (2925, false, 36), (2926, false, 36), (2932, false, 36), (2933, false, 36), (2934, false, 36), (2936, false, 36), (2937, false, 36), (2948, false, 36), (2949, false, 36), (2950, false, 36), (2952, false, 36), (2953, false, 36), (2956, false, 36), (2957, false, 36), (2958, false, 36), (2980, false, 36), (2982, false, 36), (2984, false, 36), (2988, false, 36), (2990, false, 36), (2996, false, 36), (2998, false, 36), (3000, false, 36), (3044, false, 36), (3045, false, 36), (3046, false, 36), (3048, false, 36), (3049, false, 36), (3052, false, 36), (3053, false, 36), (3054, false, 36), (3060, false, 36), (3061, false, 36), (3062, false, 36), (3064, false, 36), (3076, false, 36), (3077, false, 36), (3078, false, 36), (3080, false, 36), (3081, false, 36), (3084, false, 36), (3085, false, 36), (3086, false, 36), (3108, false, 36), (3110, false, 36), (3112, false, 36), (3116, false, 36), (3118, false, 36), (3124, false, 36), (3126, false, 36), (3128, false, 36)] (by decide +kernel) x
    hrows hbounds hidx

