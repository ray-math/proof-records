import ProofLab.Erdos1011N41S8L5R47J37T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 3 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 3 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t3_sparse2)
    (cert := [(0, true, 47), (2, true, 8), (3, true, 47), (4, true, 36), (5, true, 36), (8, true, 36), (11, true, 11), (12, true, 11), (13, true, 36), (14, true, 12), (15, true, 5), (16, true, 6), (17, true, 3), (18, true, 8), (19, true, 36), (20, true, 47), (21, true, 36), (22, true, 12), (23, true, 175), (26, true, 11), (27, true, 36), (28, true, 12), (30, true, 11), (31, true, 11), (32, true, 11), (34, true, 12), (35, true, 36), (36, true, 12), (38, true, 36), (39, true, 11), (40, true, 11), (41, true, 3), (43, true, 47), (44, true, 11), (45, true, 12), (47, true, 12), (50, true, 12), (51, true, 48), (53, true, 11), (54, true, 11), (55, true, 11), (57, true, 12), (58, true, 12), (59, true, 36), (61, true, 12), (62, true, 6), (63, true, 47), (64, true, 47), (65, true, 36), (66, true, 11), (67, false, 11), (68, false, 175), (69, true, 119)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 3 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 3 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t3_sparse2)
    (cert := [(0, true, 2), (1, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (13, true, 2), (14, true, 2), (22, true, 2), (24, true, 2), (25, true, 20), (27, true, 2), (29, true, 2), (33, true, 2), (35, true, 2), (37, true, 2), (38, true, 2), (42, true, 2), (43, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (52, true, 4), (56, true, 2), (59, true, 4), (60, true, 1), (63, true, 2), (65, true, 2), (68, true, 2), (69, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
