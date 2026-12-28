import ProofLab.Erdos1011N41S8L5R63J37T3Sparse50

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf100 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse50)
    (cert := [(0, true, 13), (1, true, 13), (2, true, 1), (3, true, 12), (4, true, 25), (5, true, 1), (6, true, 12), (7, true, 11), (14, true, 1), (15, true, 6), (16, true, 6), (17, true, 1), (18, true, 6), (19, true, 1), (21, true, 12), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 6), (27, true, 31), (29, true, 6), (30, true, 1), (32, true, 6), (33, true, 1), (35, true, 50), (37, true, 1), (38, true, 12), (39, true, 1), (40, true, 1), (42, true, 1), (44, true, 1), (47, true, 22), (48, true, 12), (49, true, 12), (50, true, 18), (53, true, 12), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 1), (58, true, 12), (60, true, 7), (61, true, 8), (62, true, 3), (63, true, 12), (66, true, 12), (67, true, 1), (68, true, 12), (69, true, 24), (70, true, 1), (71, true, 7), (73, true, 1), (75, true, 1), (77, true, 6), (79, true, 6), (80, true, 13), (81, true, 12), (82, true, 12), (83, true, 1), (104, true, 22), (105, true, 24), (106, false, 31), (107, false, 50), (108, false, 1), (109, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse50_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf101 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse50)
    (cert := [(0, true, 3), (1, true, 5), (6, true, 3), (8, true, 3), (9, true, 3), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (18, true, 1), (20, true, 1), (21, true, 1), (26, true, 1), (27, true, 5), (28, true, 2), (29, true, 1), (31, true, 20), (34, true, 2), (35, true, 29), (36, true, 2), (38, true, 4), (41, true, 2), (43, true, 2), (45, true, 2), (46, true, 2), (47, true, 5), (48, true, 1), (49, true, 1), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 2), (55, true, 1), (59, true, 2), (64, true, 2), (65, true, 2), (66, true, 4), (68, true, 2), (69, true, 6), (72, true, 3), (74, true, 2), (76, true, 2), (78, true, 3), (79, true, 1), (80, true, 3), (81, true, 5), (82, true, 1), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 2), (103, true, 2), (104, true, 5), (105, true, 2), (106, false, 5), (107, false, 29), (109, true, 5), (110, false, 3), (111, false, 21)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1196, false, 2), (1197, false, 2), (1198, false, 2), (1204, false, 2), (1206, false, 2), (1220, false, 2), (1222, false, 2), (1224, false, 2), (1228, false, 2), (1230, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse50_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
