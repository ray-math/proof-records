import ProofLab.Erdos1011N41S8L7R127J21T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t3_sparse2)
    (cert := [(0, true, 278), (1, true, 354), (3, true, 354), (4, true, 221), (5, true, 354), (6, true, 239), (7, true, 48), (8, true, 162), (9, true, 76), (10, true, 710), (12, true, 106), (14, true, 115), (15, true, 106), (16, true, 78), (17, true, 106), (18, true, 78), (19, true, 20), (20, true, 26), (21, true, 52), (22, true, 30), (23, true, 9), (24, true, 78), (25, true, 78), (26, true, 20), (27, true, 78), (28, true, 20), (29, true, 96), (30, true, 78), (31, true, 10), (32, true, 10), (33, true, 52), (34, true, 26), (35, true, 78), (36, true, 78), (38, true, 30), (39, true, 48), (40, true, 78), (44, true, 115), (45, true, 39), (47, true, 145), (48, true, 30), (49, true, 20), (51, true, 76), (52, true, 19), (53, true, 76), (54, true, 95), (55, true, 76), (56, true, 19), (57, true, 76), (58, true, 57), (61, true, 76), (62, true, 106), (63, false, 162), (64, true, 106), (65, true, 106), (66, false, 710)])
    (bcert := [(1252, false, 76), (1253, false, 76), (1254, false, 76), (1256, false, 76), (1260, false, 76), (1262, false, 76), (1268, false, 76), (1272, false, 76), (1284, false, 76), (1286, false, 76), (1292, false, 76), (1294, false, 76), (1316, false, 76)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t3_sparse2)
    (cert := [(0, true, 1664), (1, true, 1120), (2, true, 1120), (4, true, 1664), (5, true, 1862), (6, true, 1038), (8, true, 1730), (9, true, 198), (11, true, 1384), (12, true, 840), (13, true, 82), (15, true, 840), (16, true, 548), (17, true, 840), (18, true, 548), (19, true, 428), (20, true, 382), (21, true, 72), (22, true, 280), (24, true, 642), (25, true, 548), (26, true, 428), (27, true, 454), (28, true, 428), (29, true, 626), (30, true, 454), (31, true, 214), (32, true, 214), (33, true, 418), (34, true, 36), (35, true, 548), (37, true, 454), (38, true, 454), (41, true, 188), (42, true, 266), (43, true, 280), (45, true, 227), (46, true, 94), (47, true, 1466), (48, true, 642), (49, true, 82), (50, true, 346), (51, true, 198), (52, true, 198), (53, true, 198), (54, true, 198), (57, true, 198), (59, true, 198), (60, true, 198), (61, true, 198), (62, true, 840), (63, false, 1730), (64, true, 840), (65, true, 840), (66, true, 1384)])
    (bcert := [(1252, false, 198), (1253, false, 198), (1254, false, 198), (1256, false, 198), (1260, false, 198), (1262, false, 198), (1268, false, 198), (1272, false, 198), (1284, false, 198), (1286, false, 198), (1292, false, 198), (1294, false, 198), (1316, false, 198)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
