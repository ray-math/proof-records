import ProofLab.Erdos1011LPV2S8L7MultiPilotR119J21T3RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R119 J21 t3: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R119J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 3 ++ [⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 3 ++ [⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R119J21t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R119J21t3_rows [⟨[(292, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 4), (3, true, 2), (6, true, 2), (21, true, 4), (36, true, 6), (43, true, 2), (46, true, 2), (52, true, 2), (56, true, 4), (66, true, 2), (90, true, 2), (105, true, 2), (113, true, 2), (114, true, 2), (124, true, 2), (139, true, 4), (140, true, 4), (158, true, 2), (160, true, 2), (161, true, 2), (163, true, 2), (184, true, 2), (185, true, 2), (186, true, 4), (196, true, 4), (201, true, 26), (210, true, 4), (214, true, 8), (221, true, 4), (225, true, 4), (232, true, 4), (239, true, 4), (309, true, 2), (330, true, 1), (472, true, 6), (474, true, 2), (476, true, 4), (641, false, 28)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R119J21t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R119J21t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R119J21t3_rows [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩]
    [(3, true, 4), (24, true, 16), (30, true, 20), (33, true, 4), (43, true, 4), (52, true, 28), (56, true, 38), (75, true, 28), (76, true, 20), (77, true, 10), (121, true, 258), (129, true, 58), (134, true, 20), (135, true, 46), (138, true, 28), (139, true, 20), (140, true, 10), (145, true, 58), (152, true, 10), (153, true, 20), (154, true, 28), (158, true, 116), (165, true, 8), (173, true, 8), (180, true, 8), (184, true, 28), (186, true, 20), (189, true, 8), (212, true, 20), (213, true, 10), (214, true, 28), (328, true, 29), (474, true, 20), (489, true, 8), (642, false, 258)]
    [(268, false, 10)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R119J21t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R119J21t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R119J21t3_rows [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 33), (3, true, 3), (21, true, 27), (23, true, 15), (24, true, 21), (30, true, 15), (36, true, 33), (43, true, 6), (46, true, 27), (52, true, 27), (56, true, 13), (76, true, 27), (93, true, 6), (114, true, 6), (122, true, 27), (125, true, 94), (130, true, 27), (134, true, 27), (139, true, 27), (140, true, 13), (146, true, 27), (148, true, 6), (153, true, 27), (160, true, 67), (165, true, 6), (173, true, 6), (178, true, 6), (185, true, 13), (186, true, 27), (189, true, 6), (202, true, 33), (212, true, 33), (213, true, 7), (227, true, 6), (328, true, 7), (329, true, 13), (472, true, 6), (474, true, 27), (492, true, 6), (641, true, 33), (642, true, 27), (644, false, 94)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R119J21t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R119J21t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R119J21t3_rows [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 80), (21, true, 77), (24, true, 40), (33, true, 80), (36, true, 64), (46, true, 77), (52, true, 56), (66, true, 3), (90, true, 3), (100, true, 182), (105, true, 3), (114, true, 24), (122, true, 56), (124, true, 3), (126, true, 56), (134, true, 24), (139, true, 37), (140, true, 6), (148, true, 40), (161, true, 40), (163, true, 3), (165, true, 24), (173, true, 24), (178, true, 8), (180, true, 16), (185, true, 12), (186, true, 31), (188, true, 16), (189, true, 8), (200, true, 6), (202, true, 64), (204, true, 16), (212, true, 37), (213, true, 22), (217, true, 22), (228, true, 40), (309, true, 3), (330, true, 17), (472, true, 64), (474, true, 40), (477, true, 24), (487, true, 16), (641, true, 61), (642, true, 56), (643, false, 182), (644, true, 56)]
    [] (by decide +kernel) x
    hrows hbounds hidx

