import ProofLab.Erdos1011N41S8L5R125J37T2Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse17)
    (cert := [(1, true, 4), (2, true, 6), (4, true, 6), (7, true, 13), (8, true, 7), (9, true, 2), (10, true, 6), (11, true, 13), (12, true, 4), (13, true, 6), (14, true, 2), (15, true, 4), (16, true, 4), (19, true, 4), (21, true, 11), (22, true, 5), (24, true, 6), (25, true, 17), (28, true, 6), (30, true, 4), (31, true, 12), (33, true, 37), (37, true, 12), (41, true, 6), (42, true, 2), (47, true, 4), (48, true, 5), (49, true, 7), (51, true, 11), (53, true, 8), (58, true, 4), (61, true, 4), (62, true, 2), (63, true, 11), (64, true, 6), (68, true, 11), (69, false, 5), (70, true, 6), (71, true, 23), (72, false, 19), (73, false, 41)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse17)
    (cert := [(0, true, 5), (3, true, 10), (5, true, 4), (6, true, 4), (7, true, 10), (8, true, 10), (10, true, 4), (15, true, 2), (16, true, 2), (17, true, 3), (18, true, 1), (19, true, 2), (20, true, 1), (21, true, 14), (22, true, 9), (23, true, 1), (24, true, 5), (25, true, 13), (26, true, 1), (27, true, 35), (28, true, 4), (29, true, 3), (30, true, 2), (32, true, 6), (34, true, 5), (35, true, 3), (36, true, 3), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 7), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 2), (49, true, 6), (50, true, 1), (51, true, 8), (52, true, 4), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 5), (59, true, 1), (60, true, 1), (62, true, 1), (63, true, 13), (64, true, 4), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 14), (69, false, 9), (70, true, 4), (71, true, 18), (72, false, 12), (73, true, 3), (74, false, 35)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1268, false, 1), (1272, false, 1), (1284, false, 1), (1292, false, 1), (1300, false, 1), (1316, false, 1), (1324, false, 1), (1332, false, 1), (1348, false, 1), (1356, false, 1), (1364, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
