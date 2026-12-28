import ProofLab.Erdos1011N41S8L5R125J37T2Sparse25

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse25)
    (cert := [(0, true, 333), (1, true, 129), (3, true, 75), (4, true, 43), (5, true, 306), (7, true, 274), (8, true, 145), (9, true, 145), (10, true, 87), (11, true, 27), (12, true, 16), (13, true, 145), (14, true, 43), (15, true, 322), (16, true, 333), (17, true, 333), (18, true, 306), (19, true, 16), (20, true, 43), (21, true, 16), (22, true, 87), (23, true, 145), (24, true, 247), (25, true, 188), (26, true, 510), (27, true, 204), (31, true, 87), (32, true, 103), (33, true, 87), (34, true, 290), (35, true, 87), (37, true, 16), (38, true, 16), (39, true, 32), (40, true, 306), (41, true, 145), (42, true, 290), (43, true, 16), (44, true, 290), (45, true, 306), (46, true, 16), (47, true, 29), (48, true, 203), (49, true, 16), (50, true, 16), (52, true, 32), (53, true, 87), (54, true, 58), (56, true, 235), (57, true, 338), (58, true, 290), (59, true, 43), (60, true, 16), (61, true, 16), (62, true, 16), (63, true, 16), (64, true, 16), (65, true, 32), (66, true, 16), (68, true, 16), (69, true, 16), (70, true, 16), (71, true, 16), (72, true, 32), (73, true, 27), (74, true, 16), (75, true, 16), (76, true, 16), (77, true, 11), (80, true, 16), (81, true, 333), (83, true, 655), (84, true, 365), (85, true, 306), (86, true, 161), (87, false, 639)])
    (bcert := [(1126, false, 16), (1134, false, 16), (1142, false, 16), (1158, false, 16), (1166, false, 16), (1190, false, 16), (1198, false, 16), (1252, false, 27), (1253, false, 27), (1256, false, 27), (1257, false, 11), (1260, false, 27), (1261, false, 11), (1268, false, 27), (1284, false, 27), (1288, false, 16), (1292, false, 11), (1300, false, 11), (1316, false, 27), (1320, false, 16), (1324, false, 27), (1332, false, 11), (1348, false, 27), (1352, false, 16), (1356, false, 11), (1364, false, 11)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse25_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse25)
    (cert := [(0, true, 22), (2, true, 6), (3, true, 18), (5, true, 18), (6, true, 6), (7, true, 6), (15, true, 22), (16, true, 6), (17, true, 34), (18, true, 34), (25, true, 6), (28, true, 22), (29, true, 34), (30, true, 22), (36, true, 6), (38, true, 4), (40, true, 6), (41, true, 6), (44, true, 4), (50, true, 2), (51, true, 2), (55, true, 3), (56, true, 34), (57, true, 22), (58, true, 6), (59, true, 20), (64, true, 4), (67, true, 4), (71, true, 4), (73, true, 4), (74, true, 4), (78, true, 16), (79, true, 12), (81, true, 34), (83, true, 28), (85, true, 34), (86, true, 6), (87, true, 72)])
    (bcert := [(1126, false, 16), (1134, false, 16), (1142, false, 16), (1158, false, 16), (1174, false, 4), (1190, false, 16), (1206, false, 4), (1222, false, 16), (1238, false, 4), (1252, false, 16), (1253, false, 16), (1254, false, 12), (1256, false, 16), (1257, false, 4), (1260, false, 16), (1262, false, 12), (1268, false, 16), (1270, false, 12), (1272, false, 16), (1284, false, 16), (1285, false, 16), (1286, false, 12), (1288, false, 4), (1289, false, 4), (1300, false, 4), (1304, false, 4), (1316, false, 16), (1317, false, 16), (1318, false, 12), (1320, false, 4), (1321, false, 4), (1332, false, 4), (1336, false, 4), (1348, false, 16), (1349, false, 16), (1350, false, 12), (1352, false, 4), (1353, false, 4), (1364, false, 4), (1368, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse25_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
