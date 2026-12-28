import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse1)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (6, true, 14), (9, true, 6), (10, true, 6), (11, true, 10), (12, true, 20), (14, true, 20), (15, true, 20), (16, true, 10), (17, true, 20), (18, true, 20), (20, true, 10), (21, true, 2), (22, true, 12), (24, true, 12), (26, true, 10), (27, true, 20), (28, true, 20), (29, true, 20), (30, true, 12), (31, true, 160), (33, true, 4), (34, true, 8), (35, true, 12), (37, true, 30), (39, true, 10), (40, true, 2), (41, true, 14), (42, true, 8), (43, true, 20), (45, true, 30), (46, true, 12), (47, true, 4), (48, true, 18), (49, true, 20), (50, true, 8), (51, true, 4), (52, true, 8), (53, true, 20), (54, true, 14), (55, true, 20), (56, true, 10), (57, true, 20), (58, true, 10), (60, true, 30), (62, true, 30), (64, true, 60), (65, true, 12), (66, true, 3), (67, true, 20), (68, true, 10), (69, true, 20), (72, true, 20), (73, true, 20), (74, false, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse1)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (19, true, 10), (20, true, 1), (23, true, 1), (25, true, 1), (26, true, 2), (28, true, 8), (29, true, 2), (30, true, 1), (32, true, 2), (34, true, 1), (35, true, 1), (36, true, 2), (38, true, 8), (39, true, 1), (42, true, 1), (43, true, 2), (44, true, 2), (46, true, 1), (48, true, 1), (49, true, 2), (50, true, 1), (52, true, 2), (53, true, 1), (55, true, 2), (57, true, 2), (59, true, 2), (61, true, 2), (63, true, 4), (65, true, 1), (69, true, 2), (70, true, 2), (72, true, 8), (73, true, 2), (74, true, 2), (76, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
