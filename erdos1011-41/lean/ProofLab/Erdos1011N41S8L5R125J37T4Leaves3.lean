import ProofLab.Erdos1011N41S8L5R125J37T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t4_sparse3)
    (cert := [(0, true, 61), (1, true, 11), (2, true, 33), (3, true, 35), (4, true, 67), (5, true, 3), (7, true, 61), (8, true, 34), (10, true, 61), (11, true, 39), (12, true, 55), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 61), (18, true, 6), (19, true, 6), (20, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 57), (29, true, 47), (30, true, 63), (31, true, 55), (33, true, 57), (35, true, 4), (37, true, 55), (38, true, 55), (39, true, 4), (40, true, 4), (41, true, 8), (42, true, 31), (43, true, 16), (44, true, 63), (45, true, 4), (46, true, 2), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 8), (55, true, 4), (57, true, 55), (58, true, 50), (59, true, 67), (60, true, 20), (61, true, 4), (62, true, 6), (63, true, 6), (64, true, 2), (65, true, 4), (66, true, 4), (67, true, 4), (68, true, 8), (69, true, 4), (70, true, 2), (71, true, 4), (72, true, 4), (73, true, 4), (74, true, 4), (75, true, 4), (76, true, 4), (77, true, 4), (78, true, 8), (79, true, 4), (80, true, 4), (81, true, 4), (82, true, 2), (83, true, 2), (84, true, 4), (85, false, 6), (86, true, 61), (87, true, 57), (88, false, 6)])
    (bcert := [(1252, false, 4), (1253, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 2), (1268, false, 4), (1284, false, 4), (1288, false, 4), (1316, false, 4), (1317, false, 2), (1324, false, 4), (1325, false, 2), (1332, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t4_sparse3)
    (cert := [(0, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (6, true, 22), (7, true, 15), (8, true, 11), (9, true, 11), (10, true, 4), (11, true, 15), (12, true, 10), (13, true, 4), (21, true, 22), (22, true, 26), (27, true, 26), (28, true, 4), (29, true, 10), (30, true, 26), (31, true, 4), (32, true, 6), (33, true, 26), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 18), (38, true, 22), (43, true, 10), (44, true, 26), (50, true, 4), (56, true, 2), (57, true, 16), (58, true, 26), (59, true, 22), (87, true, 26), (88, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
