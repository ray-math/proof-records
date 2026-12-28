import ProofLab.Erdos1011N41S8L5R63J37T3Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse17)
    (cert := [(14, true, 1), (18, true, 1), (19, true, 1), (61, true, 1), (100, false, 1), (107, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse17)
    (cert := [(0, true, 6), (1, true, 7), (2, true, 8), (3, true, 4), (4, true, 14), (5, true, 9), (6, true, 23), (7, true, 2), (8, true, 6), (9, true, 2), (10, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (15, true, 2), (16, true, 27), (17, true, 2), (20, true, 10), (21, true, 2), (22, true, 17), (23, true, 2), (24, true, 42), (25, true, 1), (26, true, 4), (27, true, 1), (28, true, 86), (29, true, 6), (30, true, 65), (31, true, 6), (32, true, 2), (33, true, 2), (34, true, 8), (35, true, 6), (36, true, 2), (37, true, 4), (38, true, 4), (39, true, 6), (40, true, 8), (41, true, 3), (42, true, 6), (43, true, 3), (44, true, 2), (45, true, 5), (46, true, 4), (47, true, 6), (48, true, 2), (49, true, 8), (50, true, 4), (51, true, 4), (52, true, 10), (53, true, 2), (54, true, 7), (55, true, 4), (56, true, 6), (57, true, 6), (58, true, 7), (59, true, 1), (60, true, 4), (61, true, 8), (62, true, 4), (63, true, 2), (64, true, 2), (65, true, 4), (66, true, 6), (67, true, 6), (68, true, 2), (69, true, 2), (70, true, 6), (71, true, 6), (72, true, 2), (73, true, 4), (74, true, 4), (75, true, 6), (76, true, 4), (77, true, 2), (78, true, 2), (79, true, 6), (80, true, 2), (81, true, 6), (82, true, 4), (83, true, 2), (84, true, 6), (85, true, 2), (86, true, 6), (87, true, 4), (88, true, 6), (89, true, 6), (90, true, 6), (91, true, 4), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 4), (96, true, 8), (98, false, 42), (100, true, 29), (101, false, 65), (102, false, 10), (103, false, 17), (104, false, 87)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1196, false, 4), (1197, false, 4), (1198, false, 4), (1204, false, 4), (1206, false, 2), (1220, false, 4), (1224, false, 4), (1228, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
