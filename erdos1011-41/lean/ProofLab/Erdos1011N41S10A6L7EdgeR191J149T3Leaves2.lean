import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse2)
    (cert := [(2, true, 2), (3, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (34, true, 2), (35, true, 2), (39, true, 2), (40, true, 2), (43, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (55, true, 2), (63, true, 2), (66, true, 1), (67, true, 2), (69, true, 2), (70, true, 2), (71, false, 2), (74, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse2)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (4, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 26), (11, true, 26), (12, true, 26), (13, true, 26), (16, true, 26), (17, true, 26), (18, true, 26), (20, true, 26), (21, true, 12), (23, true, 4), (24, true, 8), (25, true, 52), (26, true, 26), (28, true, 26), (29, true, 12), (30, true, 26), (31, true, 78), (32, true, 12), (33, true, 26), (36, true, 26), (37, true, 2), (38, true, 10), (39, true, 26), (41, true, 26), (42, true, 26), (44, true, 26), (45, true, 26), (49, true, 26), (50, true, 12), (51, true, 12), (52, true, 12), (53, true, 10), (54, true, 2), (56, true, 4), (57, true, 26), (58, true, 8), (59, true, 12), (60, true, 12), (61, true, 26), (62, true, 10), (64, true, 2), (65, true, 12), (66, true, 1), (68, true, 26), (70, true, 26), (71, false, 52), (73, true, 104)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
