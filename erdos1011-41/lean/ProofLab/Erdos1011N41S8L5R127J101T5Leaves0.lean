import ProofLab.Erdos1011N41S8L5R127J101T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 5 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 5 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t5_sparse0)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (11, true, 2), (12, true, 2), (13, true, 3), (14, true, 20), (16, true, 4), (17, true, 2), (18, true, 2), (19, true, 4), (20, true, 2), (21, true, 4), (23, true, 4), (25, true, 4), (27, true, 2), (28, true, 2), (29, true, 8), (32, true, 2), (33, true, 2), (36, true, 2), (37, true, 1), (38, true, 1), (41, true, 2), (42, true, 2), (43, true, 2), (45, true, 2), (46, true, 3), (47, true, 2), (48, false, 6), (49, false, 3), (50, false, 20)])
    (bcert := [(236, false, 2), (238, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 5 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 5 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t5_sparse0)
    (cert := [(0, true, 10), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 10), (6, true, 10), (7, true, 10), (9, true, 10), (10, true, 16), (11, true, 2), (13, true, 1), (15, true, 10), (16, true, 18), (17, true, 10), (19, true, 18), (20, true, 8), (22, true, 2), (24, true, 2), (26, true, 2), (27, true, 2), (30, true, 6), (31, true, 6), (32, true, 10), (34, true, 8), (35, true, 8), (36, true, 2), (39, true, 8), (40, true, 4), (41, true, 1), (42, true, 10), (43, true, 9), (44, true, 7), (45, true, 10), (46, true, 11), (47, true, 10), (48, false, 34), (49, false, 1), (50, true, 10)])
    (bcert := [(102, false, 8), (108, false, 8), (110, false, 6), (116, false, 8), (236, false, 8), (238, false, 26)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
