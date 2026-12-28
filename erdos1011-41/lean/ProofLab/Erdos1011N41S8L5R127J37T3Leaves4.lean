import ProofLab.Erdos1011N41S8L5R127J37T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t3_sparse4)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 7), (4, true, 6), (5, true, 2), (6, true, 8), (7, true, 8), (8, true, 8), (10, true, 7), (12, true, 8), (18, true, 8), (19, true, 6), (20, true, 8), (21, true, 6), (22, true, 2), (23, true, 2), (25, true, 6), (26, true, 4), (29, true, 8), (34, true, 6), (35, true, 4), (36, true, 4), (38, true, 1), (39, true, 3), (41, true, 2), (42, true, 2), (43, true, 4), (47, true, 6), (51, true, 2), (52, true, 2), (53, true, 8), (54, true, 2), (55, true, 8), (57, true, 8), (59, true, 8), (60, true, 8), (61, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t3_sparse4)
    (cert := [(0, true, 10), (1, true, 6), (3, true, 4), (6, true, 6), (8, true, 6), (9, true, 4), (11, true, 8), (12, true, 6), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 2), (17, true, 2), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 4), (23, true, 2), (24, true, 40), (27, true, 6), (28, true, 4), (29, true, 6), (30, true, 4), (31, true, 2), (32, true, 2), (33, true, 4), (34, true, 6), (35, true, 6), (36, true, 2), (37, true, 4), (38, true, 4), (40, true, 2), (41, true, 6), (43, true, 2), (44, true, 4), (45, true, 4), (46, true, 6), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 3), (53, true, 10), (54, true, 10), (55, true, 6), (56, true, 4), (57, true, 6), (59, true, 6), (60, true, 6), (61, true, 8), (62, false, 46)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
