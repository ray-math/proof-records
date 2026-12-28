import ProofLab.Erdos1011S8EqN41l5r253j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T3 잎 2개 (파트 0). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(56, true, 10), (66, true, 10), (69, true, 10), (148, true, 2), (149, true, 2), (150, true, 2), (151, true, 2), (152, true, 2), (153, true, 2), (154, true, 2), (195, true, 10), (208, true, 15), (209, true, 5), (210, true, 5), (211, true, 15), (215, true, 10), (365, true, 10), (478, true, 5), (2349, false, 10), (2350, false, 20)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 182), (5, true, 912), (21, true, 912), (36, true, 736), (39, true, 912), (46, true, 736), (47, true, 4), (66, true, 2), (69, true, 2), (86, true, 732), (97, true, 178), (117, true, 730), (122, true, 2), (129, true, 182), (141, true, 4), (153, true, 2), (156, true, 4), (160, true, 734), (170, true, 6), (179, true, 184), (189, true, 2), (195, true, 2), (201, true, 732), (211, true, 2), (217, true, 4), (220, true, 178), (226, true, 732), (241, true, 732), (248, true, 732), (264, true, 4), (267, true, 178), (275, true, 178), (283, true, 728), (291, true, 4), (298, true, 732), (305, true, 728), (319, true, 182), (324, true, 2), (326, true, 180), (332, true, 182), (339, true, 4), (343, true, 732), (348, true, 4), (357, true, 4), (365, true, 736), (373, true, 4), (384, true, 734), (392, true, 6), (403, true, 182), (410, true, 184), (423, true, 184), (662, true, 182), (663, true, 186), (664, true, 914), (665, true, 908), (666, true, 910), (667, true, 4), (669, true, 4), (795, true, 4), (801, true, 728), (1003, true, 174), (1018, true, 2), (1020, true, 2), (1025, true, 174), (1040, true, 2), (1042, true, 2), (1046, true, 2), (1047, true, 174), (1048, true, 2), (1068, true, 2), (1071, true, 174), (1091, true, 174), (1093, true, 174), (1111, true, 174), (1113, true, 174), (1115, true, 174), (1124, true, 2), (1128, true, 2), (1130, true, 2), (1133, true, 174), (1134, true, 2), (1135, true, 174), (1136, true, 2), (1137, true, 174), (1331, false, 174), (1625, true, 2), (1626, true, 2), (1636, true, 2), (1637, true, 2), (1639, true, 2), (1640, true, 2), (1650, true, 2), (1678, true, 2), (1680, true, 2), (1681, true, 2), (1683, true, 2), (1684, true, 2), (1773, false, 2), (1874, true, 4), (1900, true, 4), (1911, true, 4), (1932, true, 4), (1958, true, 4), (1969, true, 4), (1990, true, 4), (2016, true, 4), (2027, true, 4), (2048, true, 4), (2056, false, 4), (2074, true, 4), (2085, true, 4), (2106, true, 4), (2132, true, 4), (2143, true, 4), (2164, true, 4), (2190, true, 4), (2193, false, 2), (2201, true, 4), (2222, true, 4), (2248, true, 4), (2259, true, 4), (2280, true, 4), (2306, true, 4), (2317, true, 4), (2325, false, 4), (2338, false, 4), (2339, false, 348), (2343, true, 2), (2344, true, 1), (2349, false, 3836), (2350, true, 2), (2351, false, 3652), (2352, false, 1480), (2353, false, 734), (2354, false, 3834)]
    [(2661, false, 2), (2664, false, 2), (2668, true, 2), (2670, true, 4), (2678, true, 2), (2680, false, 2), (2692, false, 4), (2693, false, 2), (2694, false, 2), (2696, false, 2), (2700, false, 2), (2708, false, 2), (2724, false, 2), (2729, true, 2), (2740, false, 2), (2756, false, 2), (2761, true, 2), (2788, false, 2), (2789, false, 4), (2792, false, 4), (2793, false, 2), (2797, false, 2), (2798, true, 2), (2808, false, 2), (2820, false, 4), (2821, false, 2), (2822, false, 2), (2824, false, 2), (2828, false, 2), (2836, false, 2), (2852, false, 4), (2853, false, 2), (2854, false, 2), (2856, false, 2), (2860, false, 2), (2868, false, 2), (2884, false, 2), (2917, false, 4), (2920, false, 4), (2921, false, 4), (2924, false, 4), (2925, false, 4), (2932, false, 4), (2936, false, 4), (2948, false, 4), (2949, false, 4), (2952, false, 4), (2953, false, 4), (2956, false, 4), (2957, false, 4), (2964, false, 4), (2968, false, 4), (2980, false, 4), (2981, false, 4), (2984, false, 4), (2985, false, 4), (2988, false, 4), (2989, false, 4), (2996, false, 4), (3000, false, 4), (3012, false, 4), (3013, false, 4), (3016, false, 4), (3020, false, 4), (3021, false, 4), (3028, false, 4), (3032, false, 4), (3044, false, 4), (3045, false, 4), (3048, false, 4), (3049, false, 4), (3052, false, 4), (3053, false, 4), (3060, false, 4), (3064, false, 4), (3076, false, 4), (3077, false, 4), (3080, false, 4), (3081, false, 4), (3084, false, 4), (3085, false, 4), (3092, false, 2), (3096, false, 4), (3108, false, 4), (3109, false, 4), (3112, false, 4), (3113, false, 4), (3116, false, 4), (3117, false, 4), (3124, false, 4), (3128, false, 4), (3140, false, 4), (3141, false, 4), (3144, false, 4), (3145, false, 4), (3148, false, 4), (3149, false, 4), (3156, false, 4), (3160, false, 4)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
