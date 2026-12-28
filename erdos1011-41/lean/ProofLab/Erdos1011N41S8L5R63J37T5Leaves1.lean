import ProofLab.Erdos1011N41S8L5R63J37T5Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t5_sparse1)
    (cert := [(0, true, 1), (2, true, 1), (3, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (21, true, 1), (22, true, 1), (23, true, 7), (24, true, 1), (25, true, 4), (29, true, 1), (30, true, 1), (39, true, 3), (40, true, 7), (45, true, 2), (47, true, 3), (50, true, 2), (51, true, 3), (52, true, 1), (53, true, 1), (55, true, 1), (56, true, 1), (58, true, 2), (61, true, 4), (64, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (72, true, 1), (75, false, 2), (79, true, 1), (80, true, 7), (81, false, 5), (82, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t5_sparse1)
    (cert := [(0, true, 151), (1, true, 10), (2, true, 76), (4, true, 18), (5, true, 62), (6, true, 44), (8, true, 6), (9, true, 14), (10, true, 28), (11, true, 28), (12, true, 28), (13, true, 6), (14, true, 14), (15, true, 6), (16, true, 81), (17, true, 6), (18, true, 18), (19, true, 2), (20, true, 14), (21, true, 62), (22, true, 28), (24, true, 28), (25, true, 248), (26, true, 6), (27, true, 14), (28, true, 6), (30, true, 56), (31, true, 6), (32, true, 6), (33, true, 6), (34, true, 14), (35, true, 20), (36, true, 14), (37, true, 42), (38, true, 42), (41, true, 137), (42, true, 56), (43, true, 20), (44, true, 56), (46, true, 28), (47, true, 56), (48, true, 42), (49, true, 14), (51, true, 84), (53, true, 62), (54, true, 14), (55, true, 56), (57, true, 6), (59, true, 56), (60, true, 31), (62, true, 81), (63, true, 6), (64, true, 34), (65, true, 6), (66, true, 14), (67, true, 20), (68, true, 42), (69, true, 28), (70, true, 151), (71, true, 157), (72, true, 46), (73, true, 14), (74, true, 6), (75, false, 137), (76, false, 6), (77, false, 6), (78, false, 14), (79, true, 62), (81, false, 276), (82, true, 213)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
