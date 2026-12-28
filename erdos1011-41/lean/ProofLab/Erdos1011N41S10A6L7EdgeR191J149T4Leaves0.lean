import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t4_sparse0)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (4, true, 18), (5, true, 180), (6, true, 198), (7, true, 198), (8, true, 198), (9, true, 198), (10, true, 198), (11, true, 198), (12, true, 180), (13, true, 198), (14, true, 198), (15, true, 198), (16, true, 198), (17, true, 198), (18, true, 198), (19, true, 18), (20, true, 378), (22, true, 198), (23, true, 198), (24, true, 18), (25, true, 18), (27, true, 198), (28, true, 198), (30, true, 18), (32, true, 198), (33, true, 22), (34, true, 22), (35, true, 220), (36, true, 132), (37, true, 22), (38, true, 22), (39, true, 22), (40, true, 220), (41, true, 88), (42, true, 22), (43, true, 22), (44, true, 220), (45, true, 18), (48, true, 18), (49, true, 18), (50, true, 18), (52, true, 162), (53, true, 54), (54, true, 18), (56, true, 18), (57, true, 36), (58, true, 180), (60, true, 9), (61, true, 90), (62, true, 198), (63, true, 198), (64, false, 18), (65, false, 378)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t4_sparse0)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 18), (11, true, 18), (14, true, 18), (15, true, 18), (16, true, 18), (17, true, 18), (18, true, 18), (19, true, 6), (21, true, 18), (22, true, 18), (23, true, 18), (24, true, 6), (26, true, 6), (27, true, 18), (28, true, 18), (29, true, 6), (31, true, 18), (33, true, 2), (34, true, 2), (35, true, 20), (36, true, 12), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 20), (41, true, 8), (42, true, 2), (43, true, 2), (44, true, 20), (46, true, 6), (47, true, 6), (49, true, 6), (51, true, 6), (52, true, 12), (53, true, 12), (55, true, 6), (56, true, 6), (58, true, 12), (59, true, 12), (60, true, 3), (61, true, 6), (62, true, 18), (64, false, 6), (65, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
