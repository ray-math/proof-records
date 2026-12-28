import ProofLab.Erdos1011N41S8L5R63J37T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t5_sparse0)
    (cert := [(1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 8), (8, true, 2), (9, true, 46), (12, true, 10), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 8), (20, true, 2), (21, true, 2), (22, true, 4), (23, true, 2), (24, true, 2), (26, true, 10), (29, true, 2), (30, true, 2), (31, true, 4), (32, true, 2), (33, true, 20), (35, true, 5), (36, true, 2), (37, true, 2), (38, true, 2), (39, false, 10), (42, false, 2), (43, false, 46)])
    (bcert := [(294, false, 6), (300, false, 6), (308, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t5_sparse0)
    (cert := [(0, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 3), (8, true, 1), (10, true, 1), (11, true, 18), (13, true, 4), (14, true, 1), (15, true, 1), (18, true, 1), (19, true, 3), (20, true, 1), (21, true, 1), (22, true, 2), (23, true, 1), (24, true, 1), (25, true, 1), (27, true, 2), (28, true, 1), (30, true, 4), (34, true, 8), (35, true, 2), (36, true, 1), (37, true, 1), (39, false, 4), (42, false, 1), (43, true, 1), (44, false, 18)])
    (bcert := [(294, false, 2), (300, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
