import ProofLab.Erdos1011LPV2S8L7Batch2R127J21T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R127 J21 t2: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R127J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 127 21 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 127 21 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R127J21t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R127J21t2_rows [⟨[(229, (1 : Int))], some (1 : Int), none⟩]
    [(56, true, 2), (121, true, 5), (129, true, 1), (145, true, 1), (158, true, 3), (308, true, 1), (632, false, 5)]
    [(121, false, 1), (230, false, 1), (236, false, 1), (248, false, 1), (260, false, 1), (292, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R127J21t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 127 21 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 127 21 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R127J21t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R127J21t2_rows [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 728), (3, true, 330), (21, true, 598), (24, true, 762), (30, true, 110), (36, true, 618), (38, true, 488), (43, true, 474), (46, true, 714), (52, true, 440), (56, true, 584), (92, true, 158), (102, true, 1826), (118, true, 144), (122, true, 584), (124, true, 460), (132, true, 460), (134, true, 14), (139, true, 6), (148, true, 110), (160, true, 440), (161, true, 474), (163, true, 460), (171, true, 6), (186, true, 6), (188, true, 158), (197, true, 4), (200, true, 2), (202, true, 460), (205, true, 4), (206, true, 2), (208, true, 144), (214, true, 6), (221, true, 6), (227, true, 110), (235, true, 144), (288, true, 3), (309, true, 454), (472, true, 762), (474, true, 330), (538, true, 144), (545, true, 14), (549, true, 110), (558, true, 158), (562, true, 144), (566, true, 110), (567, true, 144), (574, true, 14), (581, true, 110), (588, true, 144), (589, true, 130), (620, true, 144), (632, true, 584), (633, false, 1826)]
    [(1252, false, 144), (1253, false, 144), (1254, false, 144), (1256, false, 144), (1257, false, 144), (1260, false, 144), (1262, false, 144), (1268, false, 144), (1269, false, 144), (1272, false, 144), (1273, false, 144), (1284, false, 144), (1316, false, 144), (1318, false, 34), (1324, false, 34), (1326, false, 34)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R127J21t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 127 21 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 127 21 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R127J21t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R127J21t2_rows [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 74), (21, true, 116), (23, true, 116), (36, true, 42), (46, true, 116), (52, true, 116), (56, true, 42), (83, true, 242), (88, true, 42), (103, true, 42), (122, true, 42), (124, true, 24), (132, true, 24), (139, true, 6), (161, true, 42), (163, true, 24), (170, true, 2), (171, true, 4), (173, true, 42), (180, true, 42), (185, true, 6), (199, true, 2), (200, true, 4), (202, true, 24), (206, true, 6), (214, true, 6), (221, true, 6), (288, true, 3), (309, true, 18), (538, true, 42), (555, true, 42), (556, true, 42), (582, true, 32), (583, true, 42), (629, true, 42), (632, true, 42), (633, true, 42), (634, false, 242)]
    [(1252, false, 42), (1253, false, 42), (1254, false, 42), (1256, false, 42), (1257, false, 42), (1260, false, 42), (1262, false, 42), (1268, false, 42), (1269, false, 10), (1272, false, 10), (1273, false, 10), (1284, false, 42), (1286, false, 42), (1292, false, 42), (1294, false, 42), (1316, false, 42), (1320, false, 10), (1332, false, 42), (1336, false, 10)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R127J21t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 127 21 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 127 21 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R127J21t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R127J21t2_rows [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩]
    [(56, true, 2), (125, true, 10), (130, true, 2), (153, true, 2), (160, true, 4), (181, true, 1), (236, true, 1), (307, true, 1), (635, false, 10)]
    [(121, false, 2), (230, false, 1), (236, false, 1), (245, false, 2), (260, false, 1), (292, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

