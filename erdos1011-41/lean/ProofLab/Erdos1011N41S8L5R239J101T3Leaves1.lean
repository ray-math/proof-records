import ProofLab.Erdos1011N41S8L5R239J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 3 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 3 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t3_sparse1)
    (cert := [(0, true, 6), (1, true, 3), (2, true, 9), (3, true, 9), (4, true, 4), (5, true, 2), (6, true, 4), (7, true, 1), (8, true, 4), (9, true, 2), (11, true, 16), (12, true, 5), (13, true, 2), (14, true, 4), (15, true, 5), (17, true, 2), (18, true, 9), (19, true, 5), (20, true, 4), (21, true, 61), (23, true, 11), (24, true, 5), (26, true, 2), (27, true, 4), (28, true, 2), (29, true, 2), (30, true, 5), (31, true, 5), (33, true, 2), (35, true, 7), (36, true, 2), (37, true, 5), (38, true, 5), (39, true, 2), (40, true, 7), (42, true, 2), (43, true, 5), (44, true, 9), (46, true, 2), (47, true, 7), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 6), (54, true, 6), (55, true, 11), (56, true, 11), (57, true, 7), (58, true, 4), (59, true, 2), (60, true, 5), (61, true, 11), (62, false, 16), (63, true, 14), (64, false, 61)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 3 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 3 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t3_sparse1)
    (cert := [(0, true, 3), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (10, true, 1), (11, true, 3), (13, true, 1), (14, true, 2), (16, true, 1), (18, true, 2), (20, true, 2), (22, true, 2), (23, true, 3), (25, true, 1), (27, true, 2), (28, true, 1), (29, true, 1), (32, true, 1), (34, true, 1), (36, true, 1), (39, true, 1), (41, true, 1), (42, true, 1), (45, true, 2), (46, true, 1), (48, true, 1), (49, true, 1), (51, true, 2), (52, true, 1), (53, true, 3), (54, true, 3), (55, true, 3), (56, true, 3), (57, true, 1), (58, true, 2), (59, true, 1), (61, true, 3), (62, false, 3), (63, true, 2), (64, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
