import ProofLab.Erdos1011N41S8L5R125J37T2Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse11)
    (cert := [(0, true, 30), (4, true, 30), (5, true, 10), (8, true, 10), (9, true, 2), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 30), (16, true, 92), (22, true, 20), (24, true, 20), (26, true, 10), (29, true, 2), (30, true, 10), (31, true, 10), (33, true, 2), (34, true, 2), (35, true, 2), (37, true, 6), (38, true, 6), (40, true, 10), (41, true, 10), (42, true, 10), (44, true, 20), (45, true, 10), (46, true, 30), (47, true, 10), (49, true, 20), (51, true, 2), (53, true, 20), (54, true, 20), (55, true, 1), (56, true, 4), (57, true, 30), (58, true, 28), (59, true, 10), (61, true, 40), (62, true, 20), (63, true, 20), (64, true, 20), (65, true, 20), (66, true, 20), (67, true, 20), (68, true, 20), (69, false, 92), (70, true, 70), (71, true, 40), (72, true, 10)])
    (bcert := [(1126, false, 20), (1134, false, 20), (1142, false, 20), (1158, false, 20), (1166, false, 20), (1190, false, 20), (1198, false, 20), (1206, false, 20), (1252, false, 20), (1253, false, 20), (1256, false, 20), (1257, false, 20), (1260, false, 20), (1261, false, 20), (1268, false, 20), (1284, false, 20), (1285, false, 20), (1288, false, 20), (1289, false, 20), (1292, false, 20), (1293, false, 20), (1316, false, 20), (1324, false, 20), (1332, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse11)
    (cert := [(1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 3), (7, true, 1), (8, true, 1), (10, true, 1), (11, true, 1), (17, true, 10), (18, true, 5), (19, true, 3), (20, true, 1), (21, true, 2), (23, true, 1), (25, true, 9), (27, true, 2), (28, true, 1), (32, true, 1), (36, true, 1), (39, true, 1), (43, true, 1), (48, true, 1), (50, true, 1), (52, true, 1), (57, true, 5), (58, true, 4), (60, true, 1), (69, true, 10), (70, false, 3), (71, false, 2), (72, false, 9), (73, false, 6), (74, false, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
