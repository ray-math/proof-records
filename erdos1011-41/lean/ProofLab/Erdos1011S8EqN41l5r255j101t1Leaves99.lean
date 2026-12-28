import ProofLab.Erdos1011S8EqN41l5r255j101t1RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R255J101T1 잎 2개 (파트 99). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_leaf198 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r255j101t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r255j101t1Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 10), (21, true, 2), (25, true, 10), (34, true, 6), (35, true, 8), (36, true, 12), (46, true, 5), (47, true, 10), (66, true, 10), (69, true, 10), (97, true, 2), (128, true, 2), (153, true, 5), (179, true, 2), (195, true, 10), (203, true, 10), (210, true, 15), (213, true, 10), (216, true, 17), (268, true, 2), (325, true, 2), (370, true, 6), (371, true, 4), (384, true, 5), (412, true, 2), (424, true, 5), (458, true, 5), (662, true, 12), (663, true, 12), (664, true, 10), (665, true, 5), (666, true, 12), (667, true, 10), (776, true, 2), (2151, true, 10), (2152, true, 12), (2153, false, 62)]
    [(102, false, 5), (108, false, 5), (116, false, 5), (228, false, 5)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_leaf199 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r255j101t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r255j101t1Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 17), (21, true, 21), (31, true, 12), (36, true, 16), (39, true, 5), (46, true, 16), (47, true, 12), (54, true, 8), (69, true, 8), (88, true, 4), (96, true, 5), (127, true, 9), (141, true, 4), (152, true, 8), (156, true, 4), (163, true, 8), (170, true, 8), (178, true, 13), (189, true, 4), (203, true, 4), (211, true, 8), (213, true, 4), (215, true, 12), (220, true, 5), (229, true, 4), (244, true, 4), (251, true, 4), (258, true, 4), (264, true, 5), (266, true, 9), (278, true, 5), (319, true, 5), (326, true, 9), (333, true, 5), (348, true, 4), (368, true, 2), (370, true, 2), (371, true, 8), (373, true, 4), (384, true, 8), (395, true, 8), (403, true, 5), (414, true, 13), (425, true, 9), (662, true, 17), (663, true, 21), (664, true, 13), (665, true, 17), (666, true, 17), (667, true, 12), (669, true, 5), (794, true, 4), (819, true, 8), (879, true, 4), (881, true, 4), (885, true, 4), (887, true, 4), (899, true, 4), (903, true, 8), (905, true, 4), (907, true, 8), (963, true, 4), (967, true, 4), (969, true, 4), (973, true, 4), (975, true, 4), (1445, true, 8), (1475, true, 4), (1476, true, 4), (1478, true, 4), (1479, true, 4), (1485, true, 4), (1487, true, 8), (1488, true, 4), (1489, true, 8), (1517, true, 4), (1519, true, 4), (1520, true, 4), (1522, true, 4), (1523, true, 4), (1886, false, 12), (2141, false, 12), (2142, false, 1044), (2147, true, 4), (2148, true, 4), (2151, true, 12), (2152, true, 16), (2153, true, 17), (2154, false, 60), (2155, false, 70), (2156, false, 56)]
    [(2661, false, 8), (2662, true, 4), (2664, false, 8), (2665, false, 4), (2668, true, 4), (2669, false, 4), (2670, true, 8), (2676, true, 4), (2680, false, 4), (2692, false, 8), (2693, false, 4), (2694, false, 4), (2696, false, 4), (2700, false, 4), (2708, false, 4), (2724, false, 8), (2725, false, 4), (2726, false, 4), (2728, false, 4), (2732, false, 4), (2740, false, 4), (2756, false, 4), (2761, true, 4), (2789, false, 8), (2790, true, 4), (2792, false, 8), (2793, false, 4), (2797, false, 4), (2808, false, 4), (2820, false, 8), (2821, false, 4), (2822, false, 4), (2824, false, 4), (2828, false, 4), (2836, false, 4), (2852, false, 8), (2853, false, 4), (2854, false, 4), (2856, false, 4), (2860, false, 4), (2868, false, 4), (2884, false, 4), (2917, false, 12), (2918, false, 12), (2920, false, 12), (2921, false, 12), (2924, false, 12), (2925, false, 12), (2926, false, 12), (2932, false, 12), (2934, false, 12), (2936, false, 12), (2948, false, 12), (2949, false, 12), (2950, false, 12), (2952, false, 12), (2953, false, 12), (2956, false, 12), (2957, false, 12), (2958, false, 12), (2964, false, 12), (2966, false, 12), (2968, false, 12), (2980, false, 12), (2981, false, 12), (2982, false, 12), (2984, false, 12), (2985, false, 12), (2988, false, 12), (2989, false, 12), (2990, false, 12), (2996, false, 12), (2998, false, 12), (3000, false, 12), (3012, false, 12), (3013, false, 12), (3014, false, 12), (3016, false, 12), (3020, false, 12), (3021, false, 12), (3022, false, 12), (3028, false, 12), (3030, false, 12), (3032, false, 12), (3044, false, 12), (3045, false, 12), (3046, false, 12), (3048, false, 12), (3049, false, 12), (3052, false, 12), (3053, false, 12), (3054, false, 12), (3060, false, 12), (3062, false, 12), (3064, false, 12), (3076, false, 12), (3077, false, 12), (3078, false, 12), (3080, false, 12), (3081, false, 12), (3084, false, 12), (3085, false, 12), (3086, false, 12), (3092, false, 12), (3094, false, 12), (3096, false, 12), (3108, false, 12), (3109, false, 12), (3110, false, 12), (3112, false, 12), (3113, false, 12), (3116, false, 12), (3117, false, 12), (3118, false, 12), (3124, false, 12), (3126, false, 12), (3128, false, 12), (3140, false, 12), (3141, false, 12), (3142, false, 12), (3144, false, 12), (3145, false, 12), (3148, false, 12), (3149, false, 12), (3150, false, 12), (3156, false, 12), (3158, false, 12), (3160, false, 12)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
