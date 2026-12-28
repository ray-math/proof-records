import ProofLab.Erdos1011N41S8L5R125J37T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse7)
    (cert := [(0, true, 17), (1, true, 18), (3, true, 5), (4, true, 12), (7, true, 9), (8, true, 9), (10, true, 10), (11, true, 7), (12, true, 7), (13, true, 7), (15, true, 2), (16, true, 10), (17, true, 7), (18, true, 2), (19, true, 2), (20, true, 69), (21, true, 41), (22, true, 19), (23, true, 2), (24, true, 2), (25, true, 4), (26, true, 2), (27, true, 8), (28, true, 10), (29, true, 7), (30, true, 1), (31, true, 7), (33, true, 7), (34, true, 19), (35, true, 2), (36, true, 106), (39, true, 21), (40, true, 8), (45, true, 7), (46, true, 7), (47, true, 8), (48, true, 10), (49, true, 8), (50, true, 7), (51, true, 11), (52, true, 10), (53, true, 2), (54, true, 14), (55, true, 14), (56, true, 8), (57, true, 2), (58, true, 2), (59, true, 9), (60, true, 2), (61, true, 2), (62, true, 8), (63, true, 10), (64, true, 8), (65, true, 7), (67, true, 58), (68, true, 19), (69, true, 7), (70, true, 8), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (87, false, 8), (88, true, 69), (89, false, 43), (90, false, 21), (91, false, 4), (92, true, 7), (93, false, 113)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 2), (1268, false, 2), (1284, false, 2), (1288, false, 2), (1292, false, 2), (1316, false, 2), (1324, false, 2), (1332, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse7)
    (cert := [(2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (14, true, 2), (20, true, 2), (31, true, 2), (32, true, 2), (35, true, 2), (37, true, 2), (38, true, 2), (41, true, 10), (42, true, 2), (43, true, 2), (44, true, 2), (46, true, 4), (52, true, 2), (59, true, 2), (66, true, 1), (67, true, 2), (68, true, 2), (88, true, 2), (92, true, 2), (93, true, 2), (94, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
