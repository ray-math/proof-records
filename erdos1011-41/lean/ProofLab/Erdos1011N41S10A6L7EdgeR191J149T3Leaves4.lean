import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4)
    (cert := [(0, true, 27), (1, true, 27), (2, true, 27), (3, true, 27), (4, true, 27), (5, true, 27), (6, true, 27), (7, true, 27), (8, true, 27), (9, true, 27), (10, true, 9), (11, true, 27), (12, true, 27), (13, true, 16), (14, true, 20), (15, true, 36), (16, true, 9), (17, true, 27), (18, true, 27), (19, true, 369), (21, true, 18), (22, true, 36), (23, true, 36), (24, true, 36), (26, true, 36), (28, true, 31), (29, true, 5), (30, true, 36), (31, true, 36), (33, true, 27), (34, true, 9), (35, true, 21), (36, true, 10), (37, true, 41), (39, true, 5), (40, true, 5), (41, true, 21), (42, true, 41), (43, true, 14), (44, true, 41), (45, true, 4), (46, true, 5), (47, true, 36), (50, true, 36), (51, true, 18), (52, true, 18), (53, true, 36), (56, true, 72), (59, true, 36), (60, true, 9), (61, true, 27), (63, true, 72), (65, true, 18), (68, true, 27), (69, true, 27), (70, true, 18), (71, false, 36), (72, true, 27), (73, false, 369)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (11, true, 18), (12, true, 18), (13, true, 8), (14, true, 10), (15, true, 18), (17, true, 3), (18, true, 18), (20, true, 18), (21, true, 18), (22, true, 18), (23, true, 18), (25, true, 3), (27, true, 3), (28, true, 16), (29, true, 2), (30, true, 18), (32, true, 3), (33, true, 18), (35, true, 12), (36, true, 4), (37, true, 20), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 10), (42, true, 20), (43, true, 2), (44, true, 20), (48, true, 3), (49, true, 3), (52, true, 3), (54, true, 3), (55, true, 15), (57, true, 6), (58, true, 3), (61, true, 3), (62, true, 12), (64, true, 9), (66, true, 3), (67, true, 6), (68, true, 18), (69, true, 18), (70, true, 18), (71, false, 3), (72, true, 18), (73, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_subset r hr


end ProofLab.Erdos1011N41
