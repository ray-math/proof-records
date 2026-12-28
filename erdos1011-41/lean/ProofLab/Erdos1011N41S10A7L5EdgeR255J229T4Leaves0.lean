import ProofLab.Erdos1011N41S10A7L5EdgeR255J229T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 4 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 4 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t4_sparse0)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 6), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 5), (23, true, 5), (24, true, 2), (25, true, 5), (26, true, 3), (27, true, 5), (30, true, 5), (32, true, 5), (33, true, 2), (34, true, 21), (38, true, 7), (39, true, 6), (41, true, 6), (43, true, 7), (44, true, 9), (45, true, 9), (47, true, 6), (48, true, 4), (50, true, 13), (53, true, 10), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (66, true, 1), (68, true, 3), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, false, 2), (76, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 4 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 4 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t4_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (5, true, 1), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 2), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 3), (23, true, 3), (25, true, 3), (28, true, 2), (29, true, 4), (30, true, 3), (31, true, 41), (32, true, 3), (35, true, 3), (36, true, 2), (37, true, 6), (38, true, 4), (39, true, 4), (40, true, 1), (41, true, 4), (42, true, 4), (43, true, 1), (44, true, 3), (45, true, 7), (46, true, 2), (49, true, 1), (50, true, 3), (51, true, 5), (52, true, 6), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 2), (58, true, 4), (59, true, 6), (63, true, 12), (64, true, 3), (65, true, 3), (67, true, 3), (69, true, 4), (70, true, 4), (71, true, 4), (74, true, 3), (75, false, 2), (77, false, 41)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
