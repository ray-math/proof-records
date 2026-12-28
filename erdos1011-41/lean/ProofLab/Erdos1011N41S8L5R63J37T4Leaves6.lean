import ProofLab.Erdos1011N41S8L5R63J37T4Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse6)
    (cert := [(0, true, 1), (1, true, 4), (2, true, 3), (3, true, 4), (4, true, 2), (5, true, 2), (6, true, 4), (9, true, 1), (10, true, 1), (11, true, 1), (14, true, 4), (15, true, 4), (16, true, 4), (18, true, 16), (20, true, 1), (21, true, 4), (22, true, 1), (24, true, 1), (26, true, 4), (32, true, 4), (34, true, 2), (35, true, 3), (38, true, 4), (39, true, 3), (40, true, 2), (42, true, 1), (43, true, 1), (45, true, 2), (46, true, 3), (47, true, 2), (51, true, 4), (54, true, 4), (56, true, 8), (57, true, 1), (60, true, 1), (62, true, 1), (63, true, 1), (65, true, 4), (66, true, 4), (68, true, 4), (70, false, 16), (71, true, 8), (72, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse6)
    (cert := [(0, true, 4), (3, true, 4), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 1), (16, true, 4), (17, true, 2), (19, true, 20), (20, true, 2), (22, true, 2), (23, true, 26), (25, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 14), (33, true, 18), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 4), (39, true, 2), (41, true, 4), (43, true, 2), (44, true, 2), (46, true, 6), (48, true, 4), (49, true, 2), (50, true, 4), (52, true, 1), (53, true, 3), (55, true, 8), (57, true, 2), (58, true, 2), (59, true, 2), (61, true, 4), (62, true, 2), (64, true, 4), (65, true, 5), (66, true, 2), (67, true, 2), (68, true, 14), (69, false, 18), (70, true, 20), (71, false, 28), (72, false, 1), (73, false, 2), (74, false, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
