import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (10, true, 2), (11, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 2), (22, true, 1), (23, true, 1), (24, true, 11), (28, true, 2), (29, true, 1), (30, true, 1), (31, true, 2), (32, true, 2), (34, true, 2), (36, true, 2), (37, true, 2), (41, true, 2), (43, true, 2), (47, true, 1), (48, true, 1), (49, true, 1), (55, true, 2), (57, true, 2), (58, true, 1), (59, true, 1), (61, true, 4), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (72, true, 2), (73, true, 1), (74, true, 3), (75, true, 2), (76, false, 1), (77, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7)
    (cert := [(0, true, 28), (1, true, 28), (2, true, 28), (3, true, 2), (4, true, 12), (5, true, 11), (6, true, 28), (7, true, 28), (8, true, 1), (9, true, 16), (10, true, 58), (12, true, 28), (13, true, 28), (15, true, 28), (16, true, 28), (17, true, 58), (18, true, 9), (19, true, 9), (20, true, 9), (21, true, 9), (23, true, 12), (25, true, 28), (26, true, 9), (27, true, 9), (28, true, 49), (29, true, 28), (30, true, 28), (31, true, 49), (32, true, 58), (33, true, 9), (35, true, 12), (36, true, 37), (37, true, 37), (38, true, 12), (39, true, 6), (40, true, 4), (42, true, 8), (43, true, 37), (44, true, 18), (45, true, 6), (46, true, 12), (47, true, 30), (48, true, 18), (49, true, 19), (50, true, 17), (51, true, 1), (52, true, 18), (53, true, 9), (54, true, 12), (56, true, 12), (58, true, 4), (60, true, 8), (62, true, 24), (63, true, 16), (64, true, 2), (65, true, 7), (66, true, 5), (67, true, 28), (68, true, 28), (69, true, 28), (70, true, 28), (71, true, 28), (72, true, 49), (73, true, 28), (74, true, 77), (75, true, 49), (76, false, 39), (77, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_subset r hr


end ProofLab.Erdos1011N41
