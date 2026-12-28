import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(910, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(910, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse9)
    (cert := [(4, true, 1), (5, true, 1), (6, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (18, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 12), (28, true, 2), (30, true, 11), (34, true, 1), (35, true, 1), (39, true, 1), (40, true, 1), (41, true, 11), (43, true, 1), (44, true, 1), (46, true, 1), (47, true, 1), (49, true, 2), (51, true, 1), (52, true, 1), (57, true, 1), (58, true, 1), (62, true, 2), (64, true, 2), (66, true, 1), (67, true, 1), (68, true, 4), (73, true, 1), (75, true, 1), (77, true, 1), (79, true, 1), (80, true, 1), (83, true, 11), (85, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse9_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(910, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(910, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse9)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 5), (3, true, 6), (7, true, 2), (9, true, 1), (10, true, 6), (11, true, 6), (12, true, 4), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 2), (21, true, 6), (22, true, 6), (23, true, 36), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (29, true, 6), (31, true, 1), (32, true, 36), (33, true, 1), (35, true, 6), (36, true, 6), (37, true, 1), (38, true, 1), (39, true, 6), (42, true, 6), (43, true, 5), (44, true, 2), (45, true, 30), (46, true, 4), (47, true, 3), (48, true, 2), (50, true, 6), (51, true, 2), (52, true, 5), (53, true, 1), (54, true, 1), (55, true, 2), (56, true, 1), (57, true, 3), (58, true, 4), (59, true, 2), (60, true, 2), (61, true, 1), (63, true, 6), (65, true, 6), (66, true, 6), (69, true, 12), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 2), (74, true, 6), (76, true, 6), (77, true, 6), (80, true, 12), (84, true, 36), (85, true, 6), (86, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse9_subset r hr


end ProofLab.Erdos1011N41
