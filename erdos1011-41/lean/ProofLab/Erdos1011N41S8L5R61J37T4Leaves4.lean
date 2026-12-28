import ProofLab.Erdos1011N41S8L5R61J37T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 4 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 4 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t4_sparse4)
    (cert := [(0, true, 138), (1, true, 54), (2, true, 84), (4, true, 126), (5, true, 66), (7, true, 12), (8, true, 12), (9, true, 66), (10, true, 6), (11, true, 60), (12, true, 12), (13, true, 42), (18, true, 12), (19, true, 12), (20, true, 60), (21, true, 138), (22, true, 126), (23, true, 12), (24, true, 126), (25, true, 126), (26, true, 126), (27, true, 12), (28, true, 66), (30, true, 66), (32, true, 12), (33, true, 42), (34, true, 12), (35, true, 12), (36, true, 12), (37, true, 12), (39, true, 42), (41, true, 66), (42, true, 12), (44, true, 126), (45, true, 60), (46, true, 6), (47, true, 66), (49, true, 120), (51, true, 6), (52, true, 66), (53, true, 42), (54, true, 54), (56, true, 42), (57, true, 84), (58, true, 84), (60, true, 12), (61, true, 12), (62, true, 12), (63, true, 12), (65, true, 16), (66, true, 34), (67, true, 13), (68, true, 138), (69, true, 138), (70, true, 126), (71, true, 12), (72, true, 126), (73, true, 126), (74, false, 12), (75, true, 126), (76, true, 324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 4 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 4 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t4_sparse4)
    (cert := [(0, true, 16), (1, true, 16), (3, true, 16), (4, true, 16), (6, true, 16), (9, true, 6), (10, true, 6), (14, true, 16), (15, true, 16), (16, true, 16), (17, true, 16), (24, true, 16), (26, true, 16), (28, true, 6), (29, true, 6), (31, true, 112), (33, true, 16), (38, true, 16), (40, true, 6), (43, true, 10), (45, true, 4), (46, true, 8), (48, true, 6), (49, true, 4), (50, true, 16), (52, true, 2), (53, true, 16), (55, true, 16), (56, true, 16), (59, true, 32), (64, true, 3), (67, true, 5), (68, true, 16), (69, true, 16), (70, true, 16), (72, true, 16), (73, true, 16), (74, true, 48), (75, false, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
