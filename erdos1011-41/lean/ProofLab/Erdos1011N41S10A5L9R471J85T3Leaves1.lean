import ProofLab.Erdos1011N41S10A5L9R471J85T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 ++ [⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 ++ [⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t3_sparse1)
    (cert := [(0, true, 2), (4, true, 2), (6, true, 2), (9, true, 2), (10, true, 1), (11, true, 1), (13, true, 2), (14, true, 2), (17, true, 2), (20, true, 1), (21, true, 1), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 1), (28, true, 2), (29, true, 1), (31, true, 1), (32, true, 2), (33, true, 2), (34, true, 1), (35, true, 8), (37, true, 2), (38, true, 1), (41, true, 2), (42, true, 2), (43, true, 1), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 4), (51, true, 1), (53, true, 1), (54, true, 2), (55, true, 1), (58, true, 1), (60, true, 1), (61, true, 2), (63, true, 1), (68, true, 1), (70, true, 2), (72, false, 2), (73, true, 2), (74, true, 2), (75, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R471J85t3_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 ++ [⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 ++ [⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t3_sparse1)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (7, true, 10), (8, true, 2), (12, true, 10), (13, true, 4), (14, true, 10), (15, true, 2), (16, true, 8), (17, true, 10), (18, true, 10), (19, true, 6), (21, true, 2), (22, true, 4), (23, true, 10), (24, true, 10), (25, true, 10), (27, true, 8), (30, true, 8), (31, true, 8), (32, true, 10), (33, true, 10), (34, true, 8), (36, true, 10), (39, true, 4), (40, true, 4), (43, true, 18), (49, true, 10), (50, true, 20), (52, true, 8), (53, true, 8), (54, true, 4), (55, true, 14), (56, true, 6), (57, true, 8), (59, true, 2), (60, true, 6), (61, true, 2), (62, true, 10), (64, true, 2), (65, true, 4), (66, true, 6), (67, true, 3), (69, true, 2), (71, true, 10), (73, true, 10), (74, true, 10), (75, true, 10), (76, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R471J85t3_sparse1_subset r hr


end ProofLab.Erdos1011N41
