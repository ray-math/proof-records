import ProofLab.Erdos1011N41S8L5R127J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse1)
    (cert := [(0, true, 44), (1, true, 33), (3, true, 21), (4, true, 119), (7, true, 54), (8, true, 54), (10, true, 54), (11, true, 50), (12, true, 30), (13, true, 74), (15, true, 20), (16, true, 20), (17, true, 45), (18, true, 54), (19, true, 74), (20, true, 309), (22, true, 20), (24, true, 58), (25, true, 20), (26, true, 13), (28, true, 7), (29, true, 20), (30, true, 20), (31, true, 730), (32, true, 58), (33, true, 104), (34, true, 58), (35, true, 6), (36, true, 6), (37, true, 58), (38, true, 12), (39, true, 104), (40, true, 54), (41, true, 50), (42, true, 208), (43, true, 58), (44, true, 10), (45, true, 54), (46, true, 4), (47, true, 58), (49, true, 12), (50, true, 58), (51, true, 12), (52, true, 10), (53, true, 12), (55, true, 6), (56, true, 6), (57, true, 12), (59, true, 58), (60, true, 10), (61, true, 58), (63, true, 162), (64, true, 10), (65, true, 22), (66, true, 10), (67, true, 10), (68, true, 12), (69, true, 6), (71, true, 46), (72, true, 74), (73, true, 54), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 10), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, false, 45), (87, true, 128), (88, false, 730), (89, false, 309)])
    (bcert := [(1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1257, false, 10), (1260, false, 10), (1262, false, 10), (1268, false, 10), (1270, false, 10), (1284, false, 10), (1285, false, 10), (1288, false, 10), (1289, false, 10), (1316, false, 10), (1318, false, 10), (1324, false, 10), (1326, false, 10), (1332, false, 10), (1334, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse1)
    (cert := [(0, true, 16), (1, true, 10), (2, true, 10), (3, true, 2), (4, true, 32), (5, true, 16), (6, true, 8), (8, true, 32), (9, true, 24), (11, true, 10), (12, true, 8), (13, true, 16), (14, true, 8), (16, true, 8), (18, true, 32), (19, true, 26), (21, true, 32), (23, true, 12), (26, true, 6), (27, true, 2), (31, true, 254), (32, true, 22), (33, true, 32), (34, true, 22), (36, true, 10), (37, true, 22), (38, true, 10), (39, true, 32), (40, true, 24), (42, true, 66), (43, true, 20), (46, true, 12), (47, true, 22), (48, true, 8), (49, true, 10), (50, true, 20), (51, true, 10), (52, true, 8), (53, true, 10), (54, true, 6), (55, true, 2), (56, true, 2), (57, true, 6), (58, true, 4), (59, true, 20), (62, true, 12), (63, true, 54), (65, true, 8), (70, true, 5), (71, true, 12), (72, true, 24), (73, true, 24), (74, true, 8), (87, true, 58), (88, false, 254), (89, true, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
