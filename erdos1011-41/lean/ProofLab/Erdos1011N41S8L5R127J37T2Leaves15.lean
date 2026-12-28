import ProofLab.Erdos1011N41S8L5R127J37T2Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse15)
    (cert := [(0, true, 104), (1, true, 60), (2, true, 48), (3, true, 24), (4, true, 118), (5, true, 62), (6, true, 62), (9, true, 33), (11, true, 14), (12, true, 8), (13, true, 48), (14, true, 14), (16, true, 118), (17, true, 160), (18, true, 312), (20, true, 56), (21, true, 90), (22, true, 14), (24, true, 10), (25, true, 19), (26, true, 42), (28, true, 14), (30, true, 56), (32, true, 56), (33, true, 56), (34, true, 409), (35, true, 30), (36, true, 48), (37, true, 33), (38, true, 30), (40, true, 12), (41, true, 76), (42, true, 12), (43, true, 33), (46, true, 33), (47, true, 81), (49, true, 29), (51, true, 28), (53, true, 15), (54, true, 30), (55, true, 12), (56, true, 29), (57, true, 12), (59, true, 12), (60, true, 12), (61, true, 12), (62, true, 28), (63, true, 29), (65, true, 15), (66, true, 77), (68, true, 14), (70, true, 28), (72, true, 28), (73, true, 28), (74, true, 6), (75, true, 15), (76, true, 3), (77, true, 71), (78, true, 118), (79, true, 48), (82, true, 28), (83, true, 14), (84, true, 28), (85, true, 14), (86, true, 28), (87, true, 14), (88, true, 14), (89, true, 14), (90, true, 28), (91, true, 28), (92, true, 28), (93, true, 28), (94, true, 28), (95, true, 14), (96, true, 278), (97, true, 90), (98, false, 409), (99, true, 46), (100, false, 42), (101, false, 312), (102, true, 48)])
    (bcert := [(1252, false, 28), (1253, false, 28), (1254, false, 28), (1256, false, 28), (1257, false, 14), (1260, false, 28), (1262, false, 28), (1268, false, 28), (1270, false, 28), (1284, false, 28), (1285, false, 14), (1288, false, 28), (1289, false, 14), (1316, false, 28), (1318, false, 28), (1324, false, 28), (1326, false, 28), (1332, false, 28), (1334, false, 28)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse15)
    (cert := [(0, true, 19), (1, true, 5), (2, true, 5), (3, true, 10), (4, true, 21), (5, true, 16), (6, true, 17), (7, true, 6), (8, true, 2), (9, true, 20), (10, true, 1), (12, true, 4), (15, true, 5), (16, true, 16), (17, true, 33), (19, true, 21), (21, true, 34), (23, true, 4), (24, true, 6), (25, true, 5), (26, true, 17), (27, true, 5), (29, true, 4), (31, true, 4), (34, true, 178), (35, true, 11), (37, true, 22), (38, true, 11), (39, true, 5), (41, true, 21), (43, true, 22), (44, true, 4), (45, true, 5), (46, true, 17), (47, true, 44), (48, true, 4), (49, true, 16), (50, true, 4), (51, true, 4), (52, true, 11), (54, true, 11), (56, true, 11), (58, true, 5), (63, true, 11), (64, true, 4), (65, true, 11), (66, true, 33), (67, true, 4), (68, true, 5), (69, true, 4), (71, true, 4), (75, true, 11), (78, true, 20), (79, true, 16), (80, true, 4), (81, true, 1), (96, true, 49), (97, true, 34), (98, false, 178), (99, true, 10), (100, false, 21), (101, true, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
