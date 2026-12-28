import ProofLab.Erdos1011N41S8L5R47J37T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 4 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 4 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t4_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 7), (17, true, 2), (18, true, 1), (20, true, 1), (21, true, 2), (23, true, 1), (24, true, 2), (26, true, 2), (28, true, 2), (30, true, 1), (31, true, 1), (33, true, 1), (36, true, 3), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (44, true, 2), (45, true, 2), (46, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 4 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 4 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t4_sparse0)
    (cert := [(2, true, 55), (4, true, 55), (5, true, 55), (6, true, 55), (7, true, 44), (8, true, 55), (9, true, 11), (10, true, 11), (11, true, 55), (12, true, 9), (13, true, 9), (15, true, 55), (16, true, 11), (17, true, 55), (19, true, 9), (20, true, 9), (21, true, 55), (22, true, 11), (23, true, 9), (24, true, 11), (25, true, 55), (26, true, 44), (27, true, 33), (28, true, 55), (29, true, 1), (30, true, 8), (32, true, 9), (34, true, 9), (35, true, 37), (37, true, 38), (38, true, 9), (39, true, 1), (40, true, 37), (41, true, 37), (42, true, 9), (43, true, 24), (44, true, 55), (45, true, 55), (46, true, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
