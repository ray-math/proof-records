import ProofLab.Erdos1011N41S10A6L7EdgeR501J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R501J149t3_sparse0)
    (cert := [(1, true, 4), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 4), (10, true, 6), (12, true, 2), (13, true, 2), (14, true, 6), (15, true, 2), (16, true, 6), (17, true, 4), (18, true, 4), (19, true, 6), (20, true, 6), (21, true, 4), (22, true, 2), (24, true, 2), (25, true, 4), (26, true, 6), (29, true, 2), (30, true, 48), (33, true, 10), (36, true, 2), (37, true, 2), (38, true, 6), (40, true, 4), (41, true, 2), (42, true, 2), (44, true, 2), (45, true, 6), (46, true, 4), (47, true, 2), (48, true, 10), (50, true, 6), (51, true, 4), (53, true, 4), (54, true, 6), (55, true, 10), (57, true, 6), (58, true, 2), (59, true, 2), (60, true, 6), (61, true, 4), (62, true, 20), (65, true, 2), (66, true, 2), (70, true, 6), (71, true, 6), (73, true, 2), (74, true, 2), (75, true, 3), (76, true, 6), (77, true, 6), (78, true, 6), (79, true, 6), (80, true, 2), (82, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R501J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R501J149t3_sparse0)
    (cert := [(0, true, 24), (1, true, 4), (2, true, 24), (4, true, 20), (7, true, 9), (8, true, 7), (9, true, 7), (10, true, 17), (11, true, 7), (13, true, 17), (14, true, 24), (15, true, 7), (16, true, 24), (17, true, 17), (18, true, 8), (19, true, 24), (20, true, 24), (21, true, 20), (22, true, 10), (23, true, 10), (26, true, 8), (27, true, 24), (28, true, 10), (31, true, 16), (32, true, 136), (34, true, 32), (35, true, 10), (37, true, 10), (39, true, 4), (40, true, 24), (41, true, 14), (42, true, 10), (43, true, 10), (45, true, 14), (46, true, 14), (47, true, 14), (49, true, 32), (50, true, 24), (52, true, 8), (53, true, 16), (54, true, 16), (55, true, 8), (56, true, 24), (57, true, 24), (58, true, 8), (60, true, 32), (63, true, 64), (64, true, 10), (67, true, 6), (68, true, 4), (69, true, 14), (70, true, 10), (71, true, 18), (72, true, 10), (74, true, 10), (75, true, 6), (76, true, 24), (77, true, 24), (79, true, 24), (80, true, 4), (82, true, 16), (83, false, 136)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R501J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
