import ProofLab.Erdos1011LPV2S8L7Batch2R127J21T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R127 J21 t2: reflected Farkas checks, part 1. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R127J21t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 127 21 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 127 21 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R127J21t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R127J21t2_rows [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 22), (1, true, 14), (3, true, 10), (21, true, 12), (30, true, 6), (36, true, 22), (46, true, 26), (52, true, 22), (84, true, 14), (87, true, 4), (103, true, 18), (113, true, 4), (122, true, 18), (124, true, 12), (126, true, 18), (132, true, 12), (139, true, 10), (161, true, 14), (163, true, 12), (171, true, 10), (185, true, 10), (196, true, 10), (202, true, 12), (204, true, 8), (206, true, 2), (212, true, 10), (217, true, 6), (219, true, 4), (227, true, 4), (288, true, 5), (309, true, 2), (472, true, 18), (474, true, 14), (538, true, 4), (566, true, 4), (570, true, 4), (581, true, 4), (630, true, 4), (632, true, 18), (633, true, 18), (634, true, 14), (635, true, 18)]
    [(1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1268, false, 4), (1272, false, 4), (1284, false, 4), (1285, false, 4), (1286, false, 4), (1288, false, 4), (1292, false, 4), (1293, false, 4), (1294, false, 4), (1316, false, 4)] (by decide +kernel) x
    hrows hbounds hidx

