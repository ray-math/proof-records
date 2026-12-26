import ProofLab.Erdos1011LPV2S8L5Probe1R47J37T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l5 R47 J37 t2: reflected Farkas checks, part 1. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R47J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l5_R47J37t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l5_R47J37t2_rows [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (11, true, 2), (21, true, 2), (23, true, 2), (25, true, 2), (36, true, 2), (39, true, 2), (46, true, 2), (127, true, 2), (153, true, 2), (190, true, 2), (193, true, 2), (196, true, 20), (217, true, 2), (241, true, 2), (275, true, 2), (288, true, 2), (298, true, 2), (301, true, 2), (324, true, 2), (326, true, 2), (332, true, 2), (342, true, 2), (357, true, 2), (368, true, 4), (406, true, 2), (423, true, 4), (520, true, 1), (662, true, 2), (1011, true, 2), (1012, false, 20)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R47J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l5_R47J37t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l5_R47J37t2_rows [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 66), (11, true, 44), (21, true, 66), (36, true, 44), (38, true, 22), (46, true, 44), (56, true, 22), (127, true, 44), (128, true, 22), (154, true, 2), (190, true, 2), (193, true, 44), (197, true, 44), (216, true, 44), (217, true, 22), (242, true, 2), (267, true, 22), (278, true, 2), (288, true, 66), (297, true, 2), (301, true, 22), (302, true, 44), (324, true, 22), (326, true, 66), (327, true, 44), (331, true, 2), (344, true, 2), (358, true, 2), (364, true, 44), (369, true, 24), (405, true, 2), (410, true, 22), (422, true, 18), (427, true, 10), (428, true, 40), (521, true, 2), (522, true, 31), (662, true, 66), (663, true, 66), (800, true, 44), (849, true, 22), (871, true, 22), (873, true, 22), (875, true, 22), (884, true, 22), (1011, true, 44), (1012, true, 44)]
    [(1140, false, 22), (1142, false, 22), (1144, false, 22), (1172, false, 22), (1176, false, 22), (1188, false, 44), (1189, false, 44), (1190, false, 44), (1192, false, 44), (1193, false, 44), (1196, false, 44), (1197, false, 22), (1198, false, 44), (1204, false, 22), (1206, false, 22), (1208, false, 22), (1220, false, 44), (1221, false, 44), (1222, false, 22), (1224, false, 44), (1225, false, 44), (1228, false, 22), (1229, false, 22), (1230, false, 22), (1236, false, 22), (1240, false, 22), (1252, false, 22), (1253, false, 22), (1254, false, 22), (1256, false, 22), (1257, false, 22), (1260, false, 22), (1262, false, 22), (1284, false, 22), (1285, false, 22), (1288, false, 22), (1289, false, 22), (1316, false, 22), (1317, false, 22), (1318, false, 22), (1320, false, 22), (1321, false, 22), (1324, false, 22), (1326, false, 22), (1348, false, 22), (1349, false, 22), (1352, false, 22), (1353, false, 22)] (by decide +kernel) x
    hrows hbounds hidx

