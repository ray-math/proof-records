import ProofLab.Erdos1011N41S8L5R63J37T3Sparse27

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf54 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1193, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1193, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse27)
    (cert := [(0, true, 6), (2, true, 5), (3, true, 6), (4, true, 6), (5, true, 6), (12, true, 1), (15, true, 1), (17, true, 1), (20, true, 6), (21, true, 6), (22, true, 6), (26, true, 24), (27, true, 1), (29, true, 6), (31, true, 1), (33, true, 1), (37, true, 6), (40, true, 6), (45, true, 6), (46, true, 5), (47, true, 5), (49, true, 6), (51, true, 5), (52, true, 3), (54, true, 2), (55, true, 5), (56, true, 2), (57, true, 2), (60, true, 6), (62, true, 6), (63, true, 12), (65, true, 1), (69, true, 1), (70, true, 1), (72, true, 2), (73, true, 6), (74, true, 6), (75, true, 1), (77, true, 6), (79, false, 24), (81, true, 6), (82, true, 6), (83, true, 6), (85, true, 3), (87, true, 1), (88, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse27_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf55 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse27)
    (cert := [(0, true, 14), (1, true, 4), (3, true, 12), (5, true, 12), (6, true, 10), (7, true, 12), (8, true, 2), (9, true, 10), (10, true, 4), (11, true, 2), (13, true, 2), (14, true, 12), (16, true, 2), (18, true, 10), (19, true, 4), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 100), (28, true, 124), (30, true, 14), (32, true, 2), (34, true, 14), (35, true, 14), (36, true, 14), (38, true, 14), (39, true, 14), (41, true, 28), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 14), (46, true, 14), (48, true, 14), (50, true, 28), (51, true, 12), (52, true, 2), (53, true, 2), (55, true, 14), (58, true, 6), (59, true, 8), (60, true, 28), (61, true, 28), (63, true, 42), (64, true, 2), (65, true, 4), (66, true, 12), (67, true, 2), (68, true, 14), (71, true, 7), (74, true, 10), (75, true, 12), (76, true, 2), (77, true, 14), (78, false, 14), (79, false, 100), (80, true, 42), (81, false, 14), (82, false, 28), (83, false, 124)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse27_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
