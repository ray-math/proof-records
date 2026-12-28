import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse0)
    (cert := [(0, true, 15), (2, true, 5), (5, true, 15), (6, true, 10), (7, true, 15), (8, true, 5), (9, true, 15), (10, true, 15), (11, true, 15), (12, true, 15), (13, true, 15), (14, true, 5), (15, true, 15), (16, true, 15), (17, true, 15), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 5), (22, true, 15), (25, true, 105), (27, true, 10), (29, true, 13), (30, true, 16), (31, true, 1), (32, true, 10), (33, true, 5), (34, true, 25), (37, true, 15), (38, true, 5), (39, true, 10), (40, true, 14), (42, true, 16), (43, true, 11), (44, true, 3), (45, true, 26), (46, true, 2), (47, true, 20), (49, true, 20), (51, true, 20), (53, true, 10), (54, true, 10), (55, true, 20), (57, true, 5), (58, true, 15), (59, true, 40), (61, true, 10), (62, true, 5), (63, true, 5), (65, true, 10), (66, true, 10), (67, true, 15), (68, true, 5), (70, true, 15), (72, true, 15), (74, false, 105)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse0)
    (cert := [(0, true, 10), (1, true, 5), (2, true, 10), (3, true, 5), (4, true, 5), (5, true, 5), (7, true, 5), (8, true, 10), (9, true, 10), (10, true, 5), (11, true, 10), (12, true, 10), (13, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 5), (19, true, 5), (20, true, 5), (23, true, 5), (24, true, 5), (26, true, 10), (27, true, 5), (28, true, 55), (29, true, 6), (30, true, 6), (31, true, 3), (32, true, 5), (33, true, 6), (34, true, 3), (35, true, 6), (36, true, 1), (37, true, 11), (39, true, 5), (40, true, 5), (41, true, 5), (42, true, 5), (45, true, 10), (48, true, 10), (50, true, 10), (52, true, 10), (53, true, 10), (56, true, 10), (57, true, 10), (60, true, 20), (61, true, 5), (64, true, 5), (65, true, 5), (66, true, 5), (69, true, 5), (70, true, 10), (71, true, 5), (72, true, 10), (74, true, 10), (75, false, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
