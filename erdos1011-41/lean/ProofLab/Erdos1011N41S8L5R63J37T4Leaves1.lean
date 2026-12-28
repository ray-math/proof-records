import ProofLab.Erdos1011N41S8L5R63J37T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse1)
    (cert := [(0, true, 15), (1, true, 2), (4, true, 15), (5, true, 8), (6, true, 14), (7, true, 6), (8, true, 16), (9, true, 14), (12, true, 1), (13, true, 14), (14, true, 1), (16, true, 14), (17, true, 1), (18, true, 1), (21, true, 1), (22, true, 1), (23, true, 44), (24, true, 14), (25, true, 14), (26, true, 1), (27, true, 248), (30, true, 14), (31, true, 1), (32, true, 14), (34, true, 44), (35, true, 1), (36, true, 1), (38, true, 1), (39, true, 1), (40, true, 11), (41, true, 14), (42, true, 14), (43, true, 2), (44, true, 14), (45, true, 44), (46, true, 14), (47, true, 14), (48, true, 2), (49, true, 1), (50, true, 15), (51, true, 15), (52, true, 14), (54, true, 44), (55, true, 1), (58, true, 44), (60, true, 74), (61, true, 1), (62, true, 9), (64, true, 6), (65, true, 1), (66, true, 1), (67, true, 14), (68, true, 7), (69, true, 8), (70, true, 1), (71, true, 15), (72, true, 12), (73, true, 1), (75, true, 11), (76, false, 14), (77, false, 44), (78, false, 14), (79, false, 44), (80, true, 14), (81, false, 1), (84, false, 248)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse1)
    (cert := [(0, true, 7), (2, true, 6), (3, true, 6), (4, true, 10), (5, true, 7), (6, true, 10), (7, true, 3), (8, true, 7), (10, true, 1), (11, true, 2), (13, true, 3), (15, true, 3), (19, true, 1), (20, true, 2), (23, true, 99), (24, true, 7), (25, true, 3), (28, true, 7), (29, true, 3), (33, true, 17), (37, true, 3), (40, true, 10), (41, true, 10), (42, true, 4), (45, true, 17), (46, true, 10), (47, true, 4), (50, true, 7), (51, true, 7), (53, true, 17), (56, true, 7), (57, true, 7), (59, true, 31), (63, true, 3), (69, true, 7), (70, true, 7), (71, true, 10), (72, true, 7), (74, true, 3), (75, true, 10), (77, false, 99), (79, false, 17), (80, true, 7), (84, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
