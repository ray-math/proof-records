import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse0)
    (cert := [(0, true, 20), (2, true, 12), (5, true, 44), (7, true, 20), (8, true, 98), (9, true, 20), (11, true, 12), (12, true, 8), (14, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 20), (20, true, 20), (21, true, 26), (22, true, 20), (23, true, 20), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 20), (29, true, 6), (30, true, 20), (31, true, 320), (34, true, 8), (35, true, 8), (36, true, 90), (37, true, 8), (38, true, 8), (39, true, 46), (41, true, 54), (43, true, 54), (46, true, 16), (47, true, 46), (49, true, 12), (50, true, 12), (51, true, 30), (52, true, 12), (53, true, 4), (56, true, 12), (57, true, 4), (59, true, 8), (60, true, 20), (61, true, 32), (62, true, 32), (63, true, 10), (64, true, 16), (65, true, 16), (66, true, 4), (68, true, 4), (69, true, 46), (72, true, 46), (73, true, 14), (74, true, 12), (75, true, 20), (77, true, 92), (79, true, 8), (80, true, 8), (81, true, 8), (84, true, 15), (85, true, 20), (86, true, 20), (88, true, 20), (89, false, 90), (90, false, 320)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse0)
    (cert := [(0, true, 15), (1, true, 15), (2, true, 20), (3, true, 20), (4, true, 10), (6, true, 5), (10, true, 20), (11, true, 5), (13, true, 15), (14, true, 20), (15, true, 20), (16, true, 20), (19, true, 20), (20, true, 20), (22, true, 20), (23, true, 20), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (29, true, 5), (32, true, 20), (33, true, 105), (35, true, 10), (37, true, 10), (38, true, 10), (40, true, 5), (41, true, 30), (42, true, 12), (43, true, 12), (44, true, 6), (45, true, 20), (48, true, 5), (49, true, 12), (50, true, 12), (51, true, 6), (53, true, 20), (54, true, 2), (55, true, 22), (58, true, 10), (61, true, 10), (62, true, 10), (63, true, 10), (64, true, 20), (65, true, 20), (67, true, 10), (70, true, 5), (71, true, 5), (73, true, 5), (76, true, 5), (78, true, 20), (82, true, 5), (83, true, 5), (85, true, 20), (87, true, 20), (88, true, 20), (90, true, 20), (91, false, 115)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
