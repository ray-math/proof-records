import ProofLab.Erdos1011N41S8L5R63J37T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t6_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 8), (12, true, 2), (13, true, 36), (18, true, 10), (22, true, 2), (23, true, 2), (25, true, 2), (26, true, 2), (30, true, 4), (31, true, 2), (32, true, 2), (35, true, 10), (36, true, 2), (37, true, 2), (38, true, 4), (39, true, 2), (40, true, 2), (41, true, 18), (46, true, 5), (47, true, 2), (48, true, 2), (49, true, 2), (51, false, 10), (55, false, 10), (56, false, 2), (58, false, 36)])
    (bcert := [(294, false, 6), (300, false, 6), (308, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t6_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t6_sparse0)
    (cert := [(0, true, 8), (1, true, 6), (2, true, 8), (3, true, 2), (5, true, 8), (6, true, 8), (7, true, 10), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 1), (14, true, 50), (15, true, 4), (16, true, 4), (17, true, 4), (19, true, 8), (20, true, 8), (21, true, 42), (23, true, 4), (24, true, 18), (25, true, 4), (27, true, 18), (28, true, 4), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 14), (33, true, 8), (34, true, 16), (36, true, 9), (38, true, 7), (40, true, 34), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 5), (48, true, 9), (49, true, 8), (50, false, 1), (51, false, 16), (53, false, 42), (55, false, 16), (58, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
