import ProofLab.Erdos1011N41S8L5R125J37T2Sparse23

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse23)
    (cert := [(0, true, 111), (4, true, 174), (5, true, 29), (6, true, 150), (7, true, 55), (8, true, 24), (9, true, 29), (10, true, 29), (12, true, 23), (13, true, 50), (14, true, 29), (15, true, 8), (16, true, 45), (18, true, 111), (20, true, 164), (21, true, 200), (22, true, 3), (23, true, 53), (25, true, 23), (26, true, 29), (27, true, 87), (29, true, 405), (32, true, 87), (33, true, 23), (35, true, 23), (37, true, 23), (38, true, 12), (39, true, 58), (40, true, 11), (41, true, 3), (42, true, 95), (43, true, 3), (44, true, 29), (45, true, 29), (46, true, 58), (48, true, 58), (49, true, 174), (50, true, 29), (51, true, 58), (52, true, 150), (53, true, 3), (54, true, 52), (56, true, 3), (57, true, 3), (58, true, 95), (59, true, 3), (60, true, 23), (61, true, 6), (63, true, 130), (64, true, 161), (65, true, 58), (66, true, 187), (67, true, 3), (68, true, 95), (69, true, 3), (70, true, 92), (71, true, 3), (72, true, 3), (73, true, 3), (74, true, 95), (75, true, 3), (76, true, 92), (77, true, 95), (78, true, 53), (79, true, 39), (80, true, 3), (81, true, 50), (83, true, 364), (84, true, 111), (85, false, 434), (86, true, 261)])
    (bcert := [(1126, false, 95), (1134, false, 95), (1142, false, 95), (1158, false, 95), (1166, false, 95), (1190, false, 95), (1198, false, 95), (1206, false, 3), (1222, false, 92), (1230, false, 92), (1252, false, 92), (1253, false, 92), (1256, false, 92), (1260, false, 92), (1261, false, 92), (1268, false, 92), (1272, false, 39), (1284, false, 92), (1285, false, 42), (1288, false, 50), (1292, false, 92), (1293, false, 42), (1316, false, 92), (1317, false, 39), (1320, false, 53), (1324, false, 92), (1325, false, 39), (1348, false, 89), (1349, false, 39), (1352, false, 50), (1356, false, 89), (1357, false, 39)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse23)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (11, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (21, true, 4), (24, true, 8), (25, true, 2), (28, true, 2), (30, true, 2), (31, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (38, true, 4), (47, true, 2), (55, true, 2), (62, true, 1), (63, true, 4), (64, true, 2), (65, true, 2), (83, true, 4), (84, true, 4), (85, true, 2), (86, false, 2), (87, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
