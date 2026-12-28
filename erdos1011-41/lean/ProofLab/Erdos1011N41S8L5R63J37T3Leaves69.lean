import ProofLab.Erdos1011N41S8L5R63J37T3Sparse69

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf138 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse69)
    (cert := [(0, true, 8), (2, true, 3), (3, true, 8), (4, true, 5), (5, true, 6), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 3), (10, true, 3), (11, true, 3), (13, true, 2), (14, true, 31), (16, true, 6), (18, true, 2), (20, true, 2), (21, true, 2), (22, true, 3), (23, true, 3), (24, true, 28), (26, true, 2), (27, true, 6), (28, true, 6), (30, true, 6), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 4), (35, true, 6), (36, true, 6), (37, true, 5), (38, true, 4), (39, true, 31), (41, true, 6), (43, true, 5), (44, true, 4), (46, true, 1), (47, true, 5), (48, true, 9), (49, true, 6), (50, true, 2), (51, true, 6), (52, true, 6), (54, true, 12), (55, true, 3), (56, true, 2), (57, true, 2), (58, true, 5), (59, true, 3), (61, true, 8), (62, true, 39), (63, true, 3), (64, true, 2), (81, true, 4), (82, true, 12), (84, true, 12), (85, true, 31), (87, false, 31), (88, false, 31)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse69_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf139 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse69)
    (cert := [(0, true, 9), (1, true, 8), (3, true, 17), (4, true, 8), (5, true, 13), (8, true, 6), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (15, true, 24), (17, true, 11), (19, true, 5), (22, true, 9), (23, true, 4), (24, true, 40), (25, true, 5), (26, true, 1), (28, true, 19), (29, true, 5), (30, true, 13), (31, true, 1), (32, true, 6), (33, true, 1), (34, true, 14), (35, true, 13), (36, true, 5), (37, true, 12), (39, true, 8), (40, true, 8), (42, true, 12), (45, true, 4), (47, true, 4), (48, true, 12), (49, true, 13), (50, true, 1), (53, true, 8), (56, true, 1), (57, true, 6), (58, true, 1), (60, true, 4), (61, true, 14), (62, true, 9), (63, true, 8), (65, true, 4), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 2), (72, true, 1), (73, true, 1), (74, true, 1), (75, true, 1), (76, true, 2), (77, true, 1), (78, true, 1), (79, true, 1), (80, true, 1), (81, true, 14), (82, true, 18), (84, true, 37), (85, true, 16), (86, true, 5), (87, false, 44), (88, true, 24), (89, false, 11)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1193, false, 1), (1196, false, 1), (1197, false, 1), (1198, false, 1), (1204, false, 1), (1220, false, 1), (1221, false, 1), (1222, false, 1), (1224, false, 1), (1225, false, 1), (1228, false, 1), (1229, false, 1), (1230, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse69_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
