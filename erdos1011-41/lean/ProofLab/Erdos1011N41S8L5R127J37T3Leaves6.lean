import ProofLab.Erdos1011N41S8L5R127J37T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t3_sparse6)
    (cert := [(0, true, 80), (1, true, 36), (3, true, 42), (4, true, 22), (6, true, 90), (8, true, 78), (9, true, 14), (10, true, 12), (11, true, 228), (13, true, 2), (14, true, 12), (15, true, 12), (16, true, 14), (17, true, 14), (18, true, 14), (19, true, 90), (20, true, 72), (21, true, 72), (22, true, 56), (23, true, 2), (24, true, 8), (25, true, 72), (26, true, 78), (28, true, 2), (29, true, 78), (30, true, 78), (32, true, 90), (33, true, 2), (34, true, 14), (35, true, 2), (36, true, 72), (37, true, 66), (39, true, 12), (40, true, 12), (41, true, 66), (43, true, 26), (44, true, 6), (45, true, 26), (46, true, 8), (47, true, 78), (50, true, 78), (52, true, 14), (53, true, 12), (54, true, 54), (55, true, 30), (57, true, 14), (58, true, 14), (59, true, 14), (60, true, 33), (61, true, 6), (62, true, 92), (63, true, 58), (64, true, 36), (65, true, 2), (66, true, 12), (67, true, 90), (68, true, 168), (69, false, 228)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t3_sparse6)
    (cert := [(0, true, 34), (1, true, 34), (2, true, 34), (5, true, 34), (6, true, 34), (7, true, 34), (12, true, 34), (19, true, 34), (20, true, 20), (21, true, 20), (23, true, 6), (25, true, 20), (27, true, 6), (29, true, 34), (30, true, 34), (31, true, 14), (32, true, 34), (36, true, 20), (38, true, 6), (42, true, 6), (44, true, 4), (46, true, 2), (48, true, 6), (49, true, 4), (51, true, 2), (56, true, 20), (60, true, 3), (61, true, 14), (62, true, 34), (63, true, 34), (64, true, 34), (67, true, 34), (68, true, 82), (69, true, 34)])
    (bcert := [(56, true, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
