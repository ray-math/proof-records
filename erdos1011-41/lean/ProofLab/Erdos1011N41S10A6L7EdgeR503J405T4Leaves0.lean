import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t4_sparse0)
    (cert := [(2, true, 15), (4, true, 15), (6, true, 5), (7, true, 15), (8, true, 15), (10, true, 15), (12, true, 15), (13, true, 15), (14, true, 15), (15, true, 5), (16, true, 15), (17, true, 15), (18, true, 15), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 5), (25, true, 15), (26, true, 105), (28, true, 10), (30, true, 16), (31, true, 14), (33, true, 10), (34, true, 15), (36, true, 15), (37, true, 10), (38, true, 25), (39, true, 2), (40, true, 3), (41, true, 10), (42, true, 1), (43, true, 23), (44, true, 6), (45, true, 1), (46, true, 16), (47, true, 5), (48, true, 20), (50, true, 20), (52, true, 20), (55, true, 5), (56, true, 15), (57, true, 20), (59, true, 5), (60, true, 15), (61, true, 40), (63, true, 10), (64, true, 10), (66, true, 10), (67, true, 10), (68, true, 15), (69, true, 10), (70, true, 15), (71, true, 15), (73, true, 10), (74, false, 105)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t4_sparse0)
    (cert := [(0, true, 10), (1, true, 5), (2, true, 10), (3, true, 5), (5, true, 5), (7, true, 5), (8, true, 5), (9, true, 10), (10, true, 10), (11, true, 5), (12, true, 10), (13, true, 10), (14, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 5), (20, true, 5), (21, true, 5), (23, true, 5), (24, true, 5), (27, true, 10), (28, true, 5), (29, true, 55), (30, true, 6), (31, true, 6), (32, true, 3), (33, true, 5), (34, true, 6), (35, true, 3), (36, true, 6), (37, true, 1), (38, true, 11), (41, true, 5), (42, true, 5), (43, true, 5), (44, true, 5), (46, true, 10), (49, true, 10), (51, true, 10), (53, true, 10), (54, true, 10), (58, true, 10), (59, true, 10), (62, true, 20), (63, true, 5), (65, true, 5), (66, true, 5), (67, true, 5), (69, true, 5), (71, true, 10), (72, true, 5), (73, true, 10), (74, true, 10), (76, false, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
