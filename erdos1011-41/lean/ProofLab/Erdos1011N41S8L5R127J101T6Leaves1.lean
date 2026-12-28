import ProofLab.Erdos1011N41S8L5R127J101T6Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t6_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 6 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 6 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t6_sparse1)
    (cert := [(0, true, 50), (2, true, 10), (4, true, 20), (5, true, 40), (6, true, 40), (7, true, 6), (9, true, 10), (10, true, 10), (11, true, 68), (14, true, 14), (15, true, 10), (16, true, 34), (19, true, 40), (20, true, 40), (21, true, 40), (22, true, 10), (23, true, 30), (24, true, 10), (25, true, 40), (26, true, 30), (27, true, 10), (29, true, 14), (30, true, 10), (31, true, 10), (32, true, 10), (34, true, 14), (35, true, 10), (36, true, 10), (37, true, 10), (39, true, 14), (41, true, 14), (43, true, 26), (44, true, 16), (45, true, 12), (46, true, 10), (47, true, 20), (48, true, 4), (49, true, 10), (51, true, 14), (53, true, 7), (54, true, 13), (55, true, 50), (56, true, 50), (57, true, 36), (58, true, 50), (59, true, 84), (60, true, 40), (61, true, 10), (62, false, 34), (63, true, 40), (64, true, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t6_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t6_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 6 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 6 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t6_sparse1)
    (cert := [(0, true, 2), (1, true, 4), (3, true, 4), (5, true, 4), (6, true, 4), (7, true, 2), (8, true, 2), (12, true, 2), (13, true, 4), (17, true, 2), (18, true, 26), (20, true, 4), (21, true, 4), (23, true, 4), (25, true, 4), (26, true, 4), (28, true, 6), (33, true, 6), (38, true, 6), (40, true, 2), (41, true, 4), (42, true, 12), (47, true, 4), (48, true, 2), (50, true, 4), (52, true, 2), (53, true, 3), (58, true, 4), (59, true, 4), (60, true, 4), (62, true, 2), (63, false, 26)])
    (bcert := [(230, false, 2), (236, false, 2), (238, false, 2), (244, false, 2), (246, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t6_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
