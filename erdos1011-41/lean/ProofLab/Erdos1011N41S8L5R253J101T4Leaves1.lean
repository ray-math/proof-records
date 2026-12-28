import ProofLab.Erdos1011N41S8L5R253J101T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R253J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 253 101 4 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 253 101 4 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R253J101t4_sparse1)
    (cert := [(0, true, 8), (1, true, 1), (2, true, 3), (4, true, 2), (5, true, 3), (6, true, 5), (7, true, 6), (8, true, 2), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 17), (13, true, 3), (14, true, 3), (15, true, 2), (17, true, 6), (18, true, 3), (19, true, 2), (21, true, 1), (22, true, 6), (24, true, 3), (25, true, 1), (26, true, 5), (27, true, 6), (28, true, 2), (29, true, 28), (32, true, 3), (34, true, 3), (36, true, 3), (38, true, 2), (40, true, 2), (42, true, 2), (43, true, 3), (44, true, 3), (45, true, 3), (46, true, 2), (48, true, 2), (49, true, 1), (50, true, 1), (53, true, 6), (54, true, 3), (57, true, 3), (58, true, 3), (60, true, 2), (61, true, 2), (62, true, 2), (64, true, 3), (65, true, 8), (66, true, 8), (67, true, 8), (68, true, 8), (69, true, 2), (70, true, 3), (71, true, 2), (72, true, 3), (73, true, 3), (74, false, 1), (75, false, 17), (76, false, 28)])
    (bcert := [(110, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R253J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R253J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 253 101 4 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 253 101 4 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R253J101t4_sparse1)
    (cert := [(0, true, 12), (2, true, 8), (3, true, 2), (4, true, 6), (5, true, 2), (6, true, 10), (7, true, 10), (8, true, 2), (10, true, 2), (12, true, 4), (13, true, 8), (14, true, 2), (16, true, 2), (17, true, 10), (18, true, 2), (20, true, 2), (22, true, 10), (23, true, 2), (25, true, 2), (26, true, 8), (27, true, 10), (28, true, 2), (30, true, 8), (31, true, 2), (33, true, 2), (35, true, 2), (37, true, 2), (39, true, 2), (41, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (47, true, 2), (48, true, 2), (50, true, 2), (51, true, 8), (52, true, 2), (55, true, 2), (56, true, 2), (58, true, 2), (59, true, 2), (61, true, 2), (63, true, 2), (64, true, 5), (65, true, 12), (66, true, 12), (67, true, 12), (68, true, 12), (69, true, 2), (70, true, 8), (71, true, 2), (72, true, 2), (73, true, 8), (75, false, 4), (76, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R253J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
