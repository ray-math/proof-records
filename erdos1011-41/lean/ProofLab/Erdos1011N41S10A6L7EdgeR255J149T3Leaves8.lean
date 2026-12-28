import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse8)
    (cert := [(2, true, 1), (3, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (11, true, 1), (12, true, 1), (15, true, 1), (16, true, 12), (17, true, 1), (18, true, 1), (19, true, 12), (20, true, 1), (21, true, 1), (24, true, 2), (25, true, 1), (26, true, 9), (27, true, 11), (28, true, 11), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (38, true, 2), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (45, true, 1), (47, true, 2), (49, true, 2), (52, true, 4), (53, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 12), (58, true, 1), (60, true, 21), (61, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse8)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (10, true, 1), (13, true, 1), (14, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (29, true, 1), (30, true, 11), (31, true, 2), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 2), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (44, true, 2), (46, true, 2), (48, true, 1), (50, true, 1), (51, true, 4), (53, true, 1), (54, true, 1), (55, true, 1), (58, true, 1), (61, true, 1), (62, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
