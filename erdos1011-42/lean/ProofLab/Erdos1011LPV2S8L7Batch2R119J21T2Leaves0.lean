import ProofLab.Erdos1011LPV2S8L7Batch2R119J21T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R119 J21 t2: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R119J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R119J21t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R119J21t2_rows [⟨[(236, (1 : Int))], some (1 : Int), none⟩]
    [(3, true, 2), (11, true, 2), (24, true, 2), (30, true, 6), (43, true, 4), (52, true, 8), (56, true, 32), (66, true, 8), (90, true, 8), (105, true, 6), (124, true, 6), (131, true, 237), (134, true, 2), (140, true, 57), (156, true, 8), (157, true, 4), (158, true, 6), (159, true, 6), (160, true, 6), (161, true, 8), (163, true, 6), (165, true, 2), (173, true, 2), (178, true, 2), (185, true, 57), (188, true, 2), (199, true, 38), (202, true, 8), (213, true, 57), (217, true, 4), (220, true, 34), (309, true, 19), (474, true, 6), (489, true, 2), (641, false, 237)]
    [(110, false, 11), (140, false, 11), (172, false, 13), (230, false, 13), (260, false, 13), (292, false, 11)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R119J21t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R119J21t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R119J21t2_rows [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 6), (3, true, 2), (21, true, 5), (24, true, 2), (30, true, 2), (36, true, 4), (44, true, 2), (46, true, 3), (52, true, 4), (53, true, 4), (55, true, 5), (66, true, 1), (90, true, 1), (105, true, 1), (124, true, 1), (132, true, 4), (134, true, 2), (139, true, 3), (158, true, 2), (162, true, 30), (167, true, 4), (175, true, 4), (182, true, 4), (186, true, 3), (193, true, 4), (200, true, 2), (202, true, 1), (212, true, 3), (217, true, 2), (309, true, 1), (472, true, 4), (474, true, 2), (489, true, 2), (538, true, 2), (561, true, 2), (563, true, 2), (564, true, 2), (566, true, 2), (577, true, 2), (582, true, 2), (641, true, 4), (642, false, 31)]
    [(1132, false, 2), (1133, false, 2), (1134, false, 2), (1164, false, 2), (1166, false, 2), (1196, false, 2), (1198, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R119J21t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R119J21t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R119J21t2_rows [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 120), (5, true, 5), (21, true, 47), (24, true, 2), (25, true, 9), (30, true, 1), (33, true, 51), (36, true, 82), (46, true, 116), (52, true, 41), (56, true, 5), (66, true, 3), (88, true, 1), (90, true, 3), (105, true, 3), (114, true, 11), (124, true, 3), (132, true, 103), (139, true, 9), (158, true, 5), (161, true, 1), (163, true, 92), (186, true, 9), (188, true, 1), (189, true, 1), (197, true, 6), (202, true, 3), (214, true, 9), (217, true, 6), (309, true, 3), (472, true, 81), (474, true, 1), (538, true, 100), (566, true, 2), (576, true, 91), (580, true, 9), (590, true, 8), (591, true, 31), (595, true, 2), (598, true, 69), (638, true, 1), (641, true, 103), (642, true, 89)]
    [(1132, false, 9), (1133, false, 9), (1134, false, 9), (1164, false, 9), (1165, false, 7), (1166, false, 9), (1196, false, 9), (1198, false, 9), (1252, false, 100), (1253, false, 100), (1254, false, 100), (1256, false, 100), (1257, false, 100), (1260, false, 9), (1262, false, 9), (1268, false, 100), (1269, false, 69), (1270, false, 11), (1272, false, 69), (1273, false, 69), (1284, false, 100), (1285, false, 89), (1286, false, 100), (1288, false, 88), (1289, false, 88), (1292, false, 9), (1294, false, 9), (1316, false, 100), (1318, false, 91), (1332, false, 31), (1334, false, 11)] (by decide +kernel) x
    hrows hbounds hidx

