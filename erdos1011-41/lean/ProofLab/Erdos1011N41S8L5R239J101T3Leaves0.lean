import ProofLab.Erdos1011N41S8L5R239J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 3 ++ [⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 3 ++ [⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t3_sparse0)
    (cert := [(0, true, 20), (1, true, 5), (2, true, 18), (4, true, 2), (6, true, 18), (7, true, 18), (8, true, 4), (9, true, 18), (11, true, 18), (12, true, 13), (14, true, 18), (15, true, 18), (16, true, 2), (18, true, 2), (22, true, 9), (23, true, 2), (25, true, 2), (26, true, 7), (27, true, 85), (28, true, 18), (29, true, 2), (30, true, 27), (31, true, 20), (33, true, 36), (35, true, 2), (36, true, 1), (37, true, 1), (40, true, 18), (41, true, 11), (42, true, 9), (44, true, 16), (45, true, 2), (46, true, 9), (48, true, 13), (49, true, 18), (50, true, 18), (51, true, 11), (52, true, 18), (53, true, 2), (54, false, 103)])
    (bcert := [(102, false, 9), (108, false, 9), (118, false, 9), (228, false, 9), (244, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 3 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 3 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t3_sparse0)
    (cert := [(3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 14), (13, true, 4), (17, true, 12), (19, true, 2), (20, true, 2), (21, true, 2), (24, true, 12), (25, true, 6), (32, true, 2), (33, true, 2), (34, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (43, true, 6), (47, true, 3), (51, true, 14), (55, false, 12), (56, false, 12)])
    (bcert := [(118, false, 6), (244, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
