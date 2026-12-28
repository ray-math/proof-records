import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse2)
    (cert := [(0, true, 7), (1, true, 7), (2, true, 7), (3, true, 7), (4, true, 7), (6, true, 7), (7, true, 7), (8, true, 7), (9, true, 7), (10, true, 7), (12, true, 7), (13, true, 7), (14, true, 7), (15, true, 21), (16, true, 7), (17, true, 7), (18, true, 2), (19, true, 3), (21, true, 14), (26, true, 7), (27, true, 14), (28, true, 14), (30, true, 5), (31, true, 7), (32, true, 7), (33, true, 7), (34, true, 7), (35, true, 5), (37, true, 7), (38, true, 7), (39, true, 7), (40, true, 7), (42, true, 2), (43, true, 3), (44, true, 5), (46, true, 3), (48, true, 2), (49, true, 15), (50, true, 4), (53, true, 5), (54, true, 2), (55, true, 7), (56, true, 7), (57, true, 7), (58, true, 7), (59, true, 7), (60, false, 14), (61, true, 35)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse2)
    (cert := [(0, true, 1), (1, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 12), (13, true, 1), (14, true, 1), (15, true, 12), (16, true, 1), (17, true, 1), (20, true, 2), (22, true, 1), (23, true, 9), (24, true, 11), (25, true, 11), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (36, true, 2), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (43, true, 1), (45, true, 2), (47, true, 2), (51, true, 4), (52, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 12), (59, true, 1), (60, true, 21), (62, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
