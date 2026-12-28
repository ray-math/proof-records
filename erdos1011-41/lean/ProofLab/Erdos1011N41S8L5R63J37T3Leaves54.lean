import ProofLab.Erdos1011N41S8L5R63J37T3Sparse54

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf108 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse54)
    (cert := [(0, true, 4), (1, true, 6), (3, true, 11), (4, true, 10), (5, true, 4), (7, true, 11), (8, true, 10), (9, true, 7), (10, true, 1), (14, true, 1), (15, true, 1), (16, true, 10), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (22, true, 60), (26, true, 10), (27, true, 1), (29, true, 10), (30, true, 1), (31, true, 10), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 11), (38, true, 11), (39, true, 11), (40, true, 10), (43, true, 10), (44, true, 10), (48, true, 10), (51, true, 1), (53, true, 10), (55, true, 1), (56, true, 10), (58, true, 20), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (67, true, 5), (68, true, 10), (69, true, 11), (70, true, 10), (71, true, 1), (72, true, 11), (73, true, 22), (74, false, 60), (75, true, 10), (76, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse54_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf109 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse54)
    (cert := [(0, true, 6), (2, true, 2), (3, true, 6), (6, true, 6), (7, true, 6), (9, true, 6), (11, true, 4), (12, true, 4), (13, true, 2), (14, true, 2), (21, true, 26), (23, true, 6), (24, true, 4), (25, true, 2), (26, true, 4), (27, true, 2), (28, true, 28), (32, true, 6), (38, true, 6), (39, true, 6), (41, true, 10), (42, true, 6), (44, true, 2), (45, true, 2), (46, true, 4), (47, true, 8), (48, true, 6), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 6), (54, true, 6), (57, true, 6), (59, true, 12), (61, true, 4), (64, true, 4), (65, true, 1), (66, true, 2), (68, true, 6), (69, true, 6), (70, true, 4), (73, true, 12), (74, true, 6), (76, false, 30), (78, false, 6), (83, false, 28)])
    (bcert := [(180, false, 4), (300, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse54_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
