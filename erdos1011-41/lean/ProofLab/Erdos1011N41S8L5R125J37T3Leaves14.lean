import ProofLab.Erdos1011N41S8L5R125J37T3Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse14)
    (cert := [(0, true, 35), (4, true, 30), (6, true, 26), (7, true, 87), (8, true, 30), (9, true, 32), (11, true, 10), (12, true, 10), (15, true, 10), (16, true, 6), (17, true, 10), (18, true, 4), (19, true, 56), (22, true, 34), (23, true, 34), (24, true, 89), (25, true, 2), (26, true, 6), (27, true, 2), (30, true, 10), (31, true, 10), (32, true, 34), (33, true, 6), (34, true, 10), (35, true, 20), (36, true, 20), (37, true, 10), (38, true, 12), (40, true, 10), (43, true, 10), (44, true, 30), (45, true, 2), (46, true, 1), (47, true, 6), (48, true, 1), (49, true, 10), (50, true, 22), (51, true, 18), (53, true, 18), (54, true, 2), (55, true, 1), (57, true, 24), (58, true, 3), (59, true, 2), (60, true, 20), (62, true, 2), (63, true, 3), (64, true, 6), (65, true, 3), (66, true, 10), (68, true, 5), (69, true, 36), (70, true, 25), (72, true, 3), (73, true, 6), (74, true, 4), (75, true, 6), (76, true, 2), (77, true, 2), (78, true, 1), (79, true, 6), (80, true, 1), (81, true, 1), (82, true, 4), (83, true, 3), (84, true, 2), (85, true, 2), (86, true, 3), (87, true, 6), (88, true, 3), (89, true, 3), (90, true, 3), (91, true, 2), (92, true, 1), (93, false, 58), (95, true, 68), (96, true, 89)])
    (bcert := [(1252, false, 3), (1253, false, 3), (1256, false, 3), (1257, false, 2), (1260, false, 3), (1261, false, 1), (1268, false, 3), (1284, false, 3), (1285, false, 3), (1288, false, 2), (1289, false, 2), (1292, false, 1), (1293, false, 1), (1316, false, 3), (1317, false, 1), (1324, false, 3), (1325, false, 1), (1348, false, 1), (1349, false, 1), (1356, false, 1), (1357, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse14)
    (cert := [(1, true, 4), (2, true, 6), (3, true, 4), (5, true, 20), (6, true, 22), (7, true, 24), (8, true, 24), (10, true, 14), (11, true, 2), (12, true, 2), (13, true, 20), (14, true, 16), (17, true, 2), (20, true, 24), (21, true, 24), (28, true, 142), (29, true, 36), (31, true, 2), (32, true, 18), (33, true, 22), (34, true, 2), (35, true, 18), (36, true, 22), (37, true, 36), (38, true, 24), (39, true, 12), (40, true, 24), (41, true, 12), (42, true, 74), (49, true, 2), (50, true, 18), (51, true, 22), (52, true, 4), (56, true, 4), (60, true, 14), (61, true, 24), (66, true, 2), (67, true, 17), (69, true, 8), (70, true, 24), (71, true, 24), (93, true, 48), (95, false, 142)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
