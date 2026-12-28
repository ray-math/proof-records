import ProofLab.Erdos1011N41S10A5L7R503J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J149t2_sparse0)
    (cert := [(3, true, 20), (4, true, 40), (5, true, 20), (7, true, 20), (8, true, 10), (9, true, 30), (10, true, 30), (11, true, 10), (12, true, 30), (13, true, 10), (14, true, 10), (17, true, 30), (18, true, 10), (19, true, 10), (21, true, 20), (22, true, 130), (23, true, 40), (24, true, 40), (25, true, 20), (27, true, 40), (28, true, 30), (29, true, 900), (32, true, 59), (33, true, 59), (34, true, 52), (35, true, 170), (37, true, 85), (38, true, 85), (39, true, 59), (40, true, 52), (41, true, 59), (42, true, 19), (43, true, 19), (44, true, 170), (46, true, 40), (47, true, 90), (48, true, 40), (49, true, 170), (52, true, 40), (53, true, 40), (54, true, 10), (55, true, 40), (56, true, 40), (57, true, 340), (59, true, 85), (61, true, 85), (62, true, 45), (63, true, 45), (64, true, 85), (67, false, 900)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J149t2_sparse0)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (12, true, 1), (15, true, 1), (16, true, 1), (19, true, 1), (20, true, 1), (22, true, 1), (23, true, 1), (26, true, 1), (30, true, 1), (31, true, 9), (32, true, 1), (33, true, 1), (36, true, 2), (37, true, 1), (38, true, 1), (39, true, 1), (41, true, 1), (45, true, 2), (46, true, 1), (48, true, 1), (50, true, 1), (51, true, 1), (53, true, 2), (58, true, 4), (60, true, 1), (61, true, 1), (64, true, 1), (65, true, 1), (67, true, 1), (69, false, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
