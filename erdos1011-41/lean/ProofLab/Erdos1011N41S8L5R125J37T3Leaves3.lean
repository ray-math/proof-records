import ProofLab.Erdos1011N41S8L5R125J37T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse3)
    (cert := [(0, true, 1), (3, true, 2), (5, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (14, true, 1), (16, true, 1), (17, true, 6), (18, true, 1), (19, true, 1), (21, true, 1), (25, true, 10), (27, true, 2), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 4), (33, true, 3), (35, true, 2), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 4), (42, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (51, true, 1), (52, true, 2), (53, true, 2), (55, true, 1), (57, true, 3), (58, true, 1), (62, true, 1), (65, true, 2), (66, true, 1), (68, true, 1), (84, false, 6), (87, false, 5), (88, true, 1), (89, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse3)
    (cert := [(0, true, 29), (1, true, 1), (2, true, 31), (3, true, 26), (4, true, 16), (5, true, 16), (6, true, 6), (7, true, 10), (9, true, 8), (10, true, 8), (12, true, 10), (13, true, 8), (14, true, 8), (15, true, 10), (17, true, 107), (18, true, 10), (20, true, 10), (21, true, 10), (22, true, 13), (23, true, 8), (24, true, 13), (26, true, 21), (28, true, 10), (31, true, 24), (32, true, 87), (33, true, 24), (34, true, 8), (36, true, 16), (37, true, 16), (40, true, 16), (41, true, 5), (43, true, 8), (44, true, 13), (45, true, 8), (46, true, 8), (47, true, 31), (48, true, 34), (49, true, 26), (50, true, 5), (52, true, 16), (53, true, 16), (54, true, 13), (56, true, 5), (57, true, 13), (58, true, 5), (59, true, 13), (60, true, 13), (61, true, 13), (63, true, 8), (64, true, 29), (65, true, 39), (66, true, 16), (67, true, 8), (69, true, 5), (70, true, 5), (71, true, 5), (72, true, 5), (73, true, 5), (74, true, 5), (75, true, 5), (76, true, 5), (77, true, 5), (78, true, 5), (79, true, 5), (80, true, 5), (81, true, 5), (82, true, 5), (83, false, 13), (84, false, 107), (85, true, 67), (86, true, 2), (87, false, 95), (88, true, 32), (89, true, 21)])
    (bcert := [(1126, false, 5), (1134, false, 5), (1142, false, 5), (1158, false, 5), (1166, false, 5), (1190, false, 5), (1198, false, 5), (1206, false, 5), (1222, false, 5), (1230, false, 5), (1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1260, false, 5), (1261, false, 5), (1262, false, 5), (1268, false, 5), (1284, false, 5), (1288, false, 5), (1316, false, 5), (1317, false, 5), (1318, false, 5), (1324, false, 5), (1325, false, 5), (1326, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
