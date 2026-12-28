import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse1)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (4, true, 4), (6, true, 19), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 1), (12, true, 3), (13, true, 4), (14, true, 4), (16, true, 1), (17, true, 4), (19, true, 4), (20, true, 4), (22, true, 4), (23, true, 4), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (29, true, 1), (31, true, 4), (32, true, 19), (33, true, 2), (34, true, 23), (36, true, 2), (37, true, 2), (38, true, 1), (40, true, 2), (41, true, 4), (44, true, 6), (46, true, 4), (47, true, 1), (49, true, 2), (50, true, 2), (51, true, 2), (54, true, 4), (55, true, 4), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 4), (61, true, 2), (62, true, 2), (63, true, 2), (66, true, 1), (68, true, 1), (70, true, 1), (72, true, 2), (73, true, 3), (75, true, 1), (76, true, 1), (78, true, 4), (80, true, 4), (81, true, 4), (82, false, 23), (83, true, 4), (84, true, 17)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse1)
    (cert := [(2, true, 20), (3, true, 20), (5, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (13, true, 20), (15, true, 20), (18, true, 20), (19, true, 20), (20, true, 20), (21, true, 30), (22, true, 20), (23, true, 20), (28, true, 10), (29, true, 20), (30, true, 20), (35, true, 280), (39, true, 50), (40, true, 24), (41, true, 24), (42, true, 2), (43, true, 20), (44, true, 20), (45, true, 10), (48, true, 50), (49, true, 24), (50, true, 24), (51, true, 2), (52, true, 4), (53, true, 4), (57, true, 20), (58, true, 20), (59, true, 10), (64, true, 10), (65, true, 20), (67, true, 20), (69, true, 50), (71, true, 50), (74, true, 100), (77, true, 25), (78, true, 20), (79, true, 20), (83, false, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
