import ProofLab.Erdos1011N41S10A5L7R503J405T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t3_sparse0)
    (cert := [(1, true, 5), (2, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (8, true, 5), (10, true, 5), (11, true, 5), (12, true, 15), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 5), (17, true, 5), (18, true, 5), (20, true, 5), (21, true, 80), (23, true, 10), (25, true, 6), (26, true, 21), (27, true, 3), (28, true, 10), (29, true, 11), (30, true, 8), (31, true, 11), (32, true, 16), (33, true, 15), (34, true, 21), (35, true, 10), (36, true, 5), (37, true, 20), (38, true, 5), (39, true, 10), (40, true, 20), (42, true, 20), (44, true, 20), (46, true, 5), (47, true, 5), (48, true, 5), (49, true, 5), (50, true, 20), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 10), (61, true, 5), (62, true, 5), (63, false, 30), (64, false, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t3_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 1), (6, true, 4), (7, true, 3), (8, true, 4), (9, true, 3), (10, true, 1), (11, true, 4), (12, true, 8), (13, true, 6), (14, true, 6), (15, true, 6), (18, true, 4), (19, true, 4), (20, true, 4), (22, true, 4), (23, true, 6), (24, true, 44), (25, true, 4), (26, true, 12), (27, true, 2), (28, true, 6), (29, true, 1), (30, true, 16), (31, true, 1), (32, true, 3), (33, true, 8), (34, true, 7), (35, true, 6), (36, true, 9), (38, true, 9), (39, true, 11), (41, true, 12), (43, true, 12), (45, true, 12), (46, true, 4), (48, true, 4), (49, true, 4), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 12), (58, true, 6), (59, true, 4), (60, true, 3), (61, true, 1), (63, false, 23), (64, true, 4), (65, false, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
