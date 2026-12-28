import ProofLab.Erdos1011N41S8L5R61J37T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse8)
    (cert := [(0, true, 3), (1, true, 3), (3, true, 3), (4, true, 3), (5, true, 1), (7, true, 1), (8, true, 3), (9, true, 3), (10, true, 1), (12, true, 3), (13, true, 1), (17, true, 3), (18, true, 17), (20, true, 1), (21, true, 3), (22, true, 11), (23, true, 4), (25, true, 4), (31, true, 3), (33, true, 4), (34, true, 1), (35, true, 3), (36, true, 2), (37, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 8), (44, true, 2), (45, true, 2), (46, true, 3), (47, true, 1), (48, true, 4), (51, true, 8), (57, true, 2), (60, true, 3), (61, true, 3), (64, true, 3), (66, true, 3), (67, false, 11), (68, false, 17)])
    (bcert := [(302, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse8)
    (cert := [(0, true, 8), (1, true, 6), (2, true, 8), (3, true, 6), (4, true, 6), (6, true, 2), (8, true, 6), (9, true, 6), (11, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 6), (19, true, 6), (21, true, 8), (22, true, 34), (23, true, 6), (24, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 8), (31, true, 6), (32, true, 2), (34, true, 6), (37, true, 8), (38, true, 2), (39, true, 2), (41, true, 6), (42, true, 12), (43, true, 2), (44, true, 2), (46, true, 2), (49, true, 2), (50, true, 4), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (58, true, 2), (59, true, 1), (60, true, 8), (61, true, 8), (62, true, 2), (63, true, 2), (64, true, 6), (65, true, 8), (66, true, 6), (67, false, 34), (68, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
