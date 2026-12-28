import ProofLab.Erdos1011N41S8L5R63J37T3Sparse51

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf102 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse51)
    (cert := [(0, true, 1), (1, true, 1), (6, true, 1), (8, true, 1), (9, true, 1), (15, true, 1), (21, true, 1), (23, true, 1), (24, true, 1), (26, true, 3), (29, true, 6), (30, true, 1), (31, true, 1), (32, true, 6), (38, true, 1), (40, true, 1), (41, true, 1), (42, true, 6), (45, true, 1), (46, true, 2), (52, true, 5), (57, true, 1), (65, true, 1), (67, true, 1), (68, true, 1), (70, true, 1), (71, true, 1), (73, true, 1), (75, true, 6), (77, false, 3), (78, false, 6), (79, false, 1), (80, true, 3), (81, false, 5), (82, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse51_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf103 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse51)
    (cert := [(0, true, 13), (1, true, 13), (2, true, 1), (3, true, 1), (4, true, 12), (5, true, 12), (6, true, 24), (7, true, 11), (10, true, 1), (11, true, 6), (12, true, 6), (13, true, 1), (14, true, 6), (16, true, 1), (17, true, 12), (18, true, 1), (19, true, 1), (20, true, 1), (22, true, 1), (25, true, 6), (26, true, 24), (27, true, 6), (28, true, 1), (29, true, 6), (30, true, 1), (32, true, 56), (33, true, 1), (34, true, 12), (35, true, 1), (36, true, 1), (37, true, 1), (39, true, 1), (42, true, 23), (43, true, 12), (44, true, 12), (45, true, 6), (46, true, 7), (47, true, 5), (48, true, 12), (49, true, 18), (50, true, 1), (51, true, 12), (53, true, 7), (54, true, 8), (55, true, 3), (56, true, 12), (58, true, 12), (59, true, 1), (60, true, 12), (61, true, 24), (62, true, 1), (63, true, 7), (64, true, 1), (66, true, 1), (68, true, 6), (69, true, 6), (70, true, 13), (71, true, 12), (72, true, 12), (74, true, 1), (75, true, 23), (76, true, 24), (77, false, 24), (78, false, 56), (79, false, 1), (82, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse51_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
