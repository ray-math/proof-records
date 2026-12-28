import ProofLab.Erdos1011N41S8L5R125J37T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse9)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (9, true, 2), (13, true, 6), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 4), (25, true, 2), (27, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (34, true, 1), (36, true, 2), (37, true, 2), (38, true, 2), (47, true, 8), (48, true, 2), (49, true, 2), (50, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse9)
    (cert := [(0, true, 12), (1, true, 4), (2, true, 6), (3, true, 6), (4, true, 6), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 6), (10, true, 12), (11, true, 6), (12, true, 6), (14, true, 6), (16, true, 6), (17, true, 6), (18, true, 6), (23, true, 6), (24, true, 6), (26, true, 6), (27, true, 12), (28, true, 12), (29, true, 12), (30, true, 12), (31, true, 12), (33, true, 6), (35, true, 3), (36, true, 12), (37, true, 12), (38, true, 6), (39, true, 12), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, false, 12), (47, true, 60), (48, true, 6), (49, true, 6), (50, true, 6)])
    (bcert := [(1126, false, 6), (1134, false, 6), (1142, false, 6), (1158, false, 6), (1174, false, 6), (1190, false, 6), (1198, false, 6), (1206, false, 6), (1222, false, 6), (1238, false, 6), (1252, false, 6), (1253, false, 6), (1256, false, 6), (1257, false, 6), (1260, false, 6), (1268, false, 6), (1272, false, 6), (1284, false, 6), (1285, false, 6), (1288, false, 6), (1289, false, 6), (1300, false, 6), (1304, false, 6), (1316, false, 6), (1317, false, 6), (1320, false, 6), (1321, false, 6), (1324, false, 6), (1332, false, 6), (1336, false, 6), (1348, false, 6), (1349, false, 6), (1352, false, 6), (1353, false, 6), (1364, false, 6), (1368, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
