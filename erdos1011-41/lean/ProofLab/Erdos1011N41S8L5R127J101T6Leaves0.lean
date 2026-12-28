import ProofLab.Erdos1011N41S8L5R127J101T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 6 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 6 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t6_sparse0)
    (cert := [(0, true, 2), (1, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 2), (9, true, 2), (10, true, 4), (12, true, 28), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 6), (21, true, 6), (23, true, 6), (25, true, 2), (26, true, 4), (27, true, 12), (31, true, 4), (32, true, 2), (33, true, 4), (35, true, 2), (36, true, 3), (39, true, 4), (40, true, 4), (41, true, 4), (43, false, 28)])
    (bcert := [(230, false, 2), (236, false, 2), (238, false, 2), (244, false, 2), (246, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t6_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 6 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 6 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t6_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 6), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (8, true, 4), (11, true, 4), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (20, true, 4), (22, true, 4), (24, true, 4), (26, true, 4), (28, true, 6), (29, true, 6), (30, true, 2), (31, true, 4), (34, true, 4), (36, true, 2), (37, true, 3), (38, true, 10), (39, true, 10), (40, true, 6), (41, true, 4), (43, true, 10), (44, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
