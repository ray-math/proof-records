import ProofLab.Erdos1011N41S8L5R127J37T2Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse17)
    (cert := [(0, true, 54), (1, true, 6), (2, true, 58), (4, true, 22), (5, true, 22), (6, true, 38), (7, true, 4), (8, true, 4), (10, true, 18), (11, true, 18), (12, true, 4), (15, true, 58), (16, true, 62), (17, true, 274), (19, true, 36), (20, true, 22), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 4), (26, true, 36), (27, true, 36), (28, true, 36), (29, true, 20), (30, true, 18), (31, true, 18), (32, true, 18), (33, true, 18), (35, true, 216), (36, true, 18), (37, true, 34), (38, true, 18), (39, true, 2), (41, true, 34), (42, true, 36), (43, true, 34), (44, true, 18), (46, true, 2), (47, true, 16), (48, true, 2), (51, true, 18), (53, true, 18), (55, true, 18), (57, true, 18), (59, true, 36), (60, true, 2), (61, true, 6), (62, true, 14), (63, true, 2), (65, true, 36), (66, true, 36), (67, true, 36), (68, true, 9), (69, true, 54), (70, true, 58), (71, true, 12), (72, true, 34), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (88, true, 2), (89, true, 2), (90, true, 120), (91, true, 22), (92, true, 20), (93, true, 18), (95, false, 4), (96, false, 234), (97, false, 274)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 2), (1262, false, 2), (1268, false, 2), (1284, false, 2), (1288, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1324, false, 2), (1325, false, 2), (1326, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse17)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 6), (4, true, 6), (5, true, 8), (9, true, 8), (13, true, 6), (14, true, 2), (16, true, 22), (18, true, 14), (20, true, 40), (23, true, 26), (25, true, 8), (29, true, 10), (30, true, 6), (31, true, 10), (32, true, 6), (33, true, 4), (34, true, 2), (35, true, 12), (36, true, 6), (38, true, 6), (40, true, 4), (44, true, 6), (45, true, 6), (49, true, 4), (50, true, 2), (52, true, 4), (54, true, 6), (56, true, 6), (58, true, 6), (62, true, 6), (64, true, 4), (68, true, 3), (69, true, 6), (70, true, 6), (71, true, 6), (73, true, 4), (74, true, 4), (77, true, 4), (81, true, 4), (86, true, 4), (87, true, 4), (90, true, 22), (91, true, 40), (92, true, 10), (93, true, 10), (95, false, 26), (96, false, 18), (97, true, 14)])
    (bcert := [(1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1268, false, 4), (1284, false, 4), (1300, false, 4), (1316, false, 4), (1332, false, 4), (1348, false, 4), (1364, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
