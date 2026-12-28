import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse1)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 3), (10, true, 1), (11, true, 3), (12, true, 2), (13, true, 1), (16, true, 1), (17, true, 3), (18, true, 2), (20, true, 23), (23, true, 4), (25, true, 2), (26, true, 2), (28, true, 1), (29, true, 1), (30, true, 2), (32, true, 4), (33, true, 2), (34, true, 2), (36, true, 1), (37, true, 1), (38, true, 3), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (45, true, 4), (46, true, 4), (49, true, 8), (50, true, 2), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 3), (57, false, 2), (63, false, 23)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse1)
    (cert := [(11, true, 2), (14, true, 4), (15, true, 2), (19, true, 10), (21, true, 2), (22, true, 2), (24, true, 12), (27, true, 2), (30, true, 2), (31, true, 2), (35, true, 2), (39, true, 2), (40, true, 2), (44, true, 2), (47, true, 2), (48, true, 4), (50, true, 1), (60, true, 10), (64, false, 2), (65, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
