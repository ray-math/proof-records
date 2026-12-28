import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse7)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 10), (5, true, 16), (6, true, 16), (7, true, 7), (8, true, 16), (9, true, 16), (10, true, 16), (11, true, 16), (12, true, 16), (13, true, 33), (14, true, 16), (15, true, 16), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 7), (21, true, 17), (22, true, 16), (23, true, 17), (24, true, 24), (29, true, 16), (30, true, 3), (31, true, 16), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 7), (36, true, 6), (37, true, 13), (38, true, 13), (39, true, 6), (40, true, 1), (41, true, 5), (42, true, 7), (43, true, 9), (44, true, 10), (45, true, 6), (46, true, 2), (47, true, 4), (48, true, 3), (49, true, 6), (50, true, 13), (51, true, 6), (52, true, 6), (53, true, 3), (54, true, 7), (55, true, 2), (56, true, 5), (57, true, 3), (58, true, 4), (59, true, 23), (60, true, 3), (61, true, 2), (62, true, 3), (63, true, 33), (64, true, 16), (66, false, 17), (67, true, 57), (69, true, 16), (70, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse7)
    (cert := [(13, true, 1), (21, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (63, true, 1), (66, false, 1), (68, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
