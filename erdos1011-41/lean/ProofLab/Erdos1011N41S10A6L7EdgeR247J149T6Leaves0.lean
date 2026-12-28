import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 6 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 6 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t6_sparse0)
    (cert := [(0, true, 9), (1, true, 9), (2, true, 9), (3, true, 9), (5, true, 9), (8, true, 9), (9, true, 9), (10, true, 9), (12, true, 9), (13, true, 9), (14, true, 45), (15, true, 9), (16, true, 9), (18, true, 6), (20, true, 21), (21, true, 17), (22, true, 10), (23, true, 9), (24, true, 9), (25, true, 9), (31, true, 27), (32, true, 20), (33, true, 7), (35, true, 126), (36, true, 27), (38, true, 27), (39, true, 31), (40, true, 10), (41, true, 37), (43, true, 3), (45, true, 27), (47, true, 7), (50, true, 37), (51, true, 37), (52, true, 28), (53, true, 28), (55, true, 27), (59, true, 81), (68, true, 9), (69, true, 9), (70, true, 9), (71, true, 9), (72, true, 9), (73, true, 9), (75, true, 27), (79, true, 9), (80, false, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t6_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 6 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 6 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t6_sparse0)
    (cert := [(0, true, 12), (1, true, 12), (3, true, 12), (4, true, 10), (5, true, 12), (6, true, 12), (7, true, 12), (11, true, 10), (12, true, 12), (13, true, 12), (14, true, 18), (15, true, 12), (16, true, 12), (17, true, 10), (19, true, 2), (21, true, 2), (25, true, 2), (26, true, 12), (27, true, 12), (28, true, 6), (29, true, 174), (30, true, 2), (34, true, 2), (36, true, 2), (37, true, 30), (38, true, 2), (40, true, 8), (41, true, 12), (42, true, 12), (44, true, 30), (46, true, 2), (48, true, 10), (49, true, 12), (50, true, 10), (54, true, 2), (56, true, 12), (57, true, 2), (58, true, 8), (59, true, 10), (60, true, 30), (61, true, 12), (62, true, 6), (63, true, 12), (64, true, 30), (65, true, 12), (66, true, 6), (67, true, 12), (69, true, 60), (74, true, 2), (76, true, 13), (77, true, 12), (78, true, 12), (79, true, 12), (82, false, 174)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
