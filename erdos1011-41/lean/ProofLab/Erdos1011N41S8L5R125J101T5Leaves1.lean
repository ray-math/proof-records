import ProofLab.Erdos1011N41S8L5R125J101T5Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t5_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 5 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 5 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t5_sparse1)
    (cert := [(1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (8, true, 5), (9, true, 1), (10, true, 1), (13, true, 4), (14, true, 10), (16, true, 1), (18, true, 1), (20, true, 1), (22, true, 2), (27, true, 2), (32, true, 2), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 4), (43, true, 1), (44, true, 1), (45, true, 1), (47, true, 1), (49, true, 2), (50, true, 2), (51, true, 1), (54, true, 1), (55, true, 1), (57, true, 1), (58, true, 5), (59, true, 1), (61, true, 5), (62, false, 4), (63, false, 10)])
    (bcert := [(110, false, 1), (118, false, 1), (236, false, 1), (238, false, 4), (244, false, 1), (246, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t5_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 5 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 5 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t5_sparse1)
    (cert := [(0, true, 17), (1, true, 14), (2, true, 14), (4, true, 14), (5, true, 14), (6, true, 3), (7, true, 3), (8, true, 19), (10, true, 5), (11, true, 1), (12, true, 2), (13, true, 5), (15, true, 14), (16, true, 14), (17, true, 3), (18, true, 14), (19, true, 3), (20, true, 17), (21, true, 3), (23, true, 5), (24, true, 3), (25, true, 3), (26, true, 3), (28, true, 5), (29, true, 3), (30, true, 3), (31, true, 3), (33, true, 5), (34, true, 5), (36, true, 5), (39, true, 9), (40, true, 1), (41, true, 9), (42, true, 3), (43, true, 8), (45, true, 2), (46, true, 6), (48, true, 5), (50, true, 5), (52, true, 5), (53, true, 2), (54, true, 17), (55, true, 17), (56, true, 12), (57, true, 17), (58, true, 22), (59, true, 14), (60, true, 3), (61, true, 19), (62, false, 5), (63, true, 14)])
    (bcert := [(238, false, 28), (246, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
