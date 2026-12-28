import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse25

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse25)
    (cert := [(0, true, 2), (1, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (22, true, 1), (25, true, 1), (27, true, 1), (29, true, 2), (34, true, 2), (35, true, 2), (38, true, 2), (41, true, 1), (42, true, 10), (46, true, 1), (48, true, 2), (50, true, 1), (52, true, 2), (56, true, 1), (58, true, 1), (59, true, 2), (60, true, 2), (61, true, 1), (64, true, 2), (65, true, 1), (67, true, 1), (68, true, 2), (69, true, 1), (70, true, 2), (71, true, 2), (73, true, 2), (74, true, 2), (76, true, 4), (80, true, 1), (82, true, 2), (83, true, 2), (86, true, 2), (88, true, 4), (89, true, 2), (91, true, 2), (92, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse25_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse25)
    (cert := [(0, true, 6), (2, true, 7), (3, true, 1), (4, true, 6), (6, true, 6), (7, true, 7), (9, true, 7), (11, true, 7), (13, true, 7), (14, true, 7), (15, true, 7), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 3), (23, true, 1), (24, true, 1), (25, true, 3), (26, true, 1), (27, true, 3), (28, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (33, true, 7), (34, true, 7), (35, true, 7), (36, true, 7), (37, true, 1), (38, true, 6), (39, true, 7), (40, true, 1), (41, true, 3), (43, true, 7), (44, true, 1), (45, true, 1), (46, true, 3), (47, true, 1), (48, true, 6), (49, true, 1), (50, true, 3), (51, true, 1), (53, true, 1), (54, true, 1), (55, true, 1), (56, true, 3), (57, true, 1), (58, true, 3), (59, true, 6), (61, true, 3), (62, true, 1), (63, true, 1), (64, true, 6), (65, true, 3), (66, true, 1), (67, true, 3), (68, true, 6), (69, true, 3), (72, true, 1), (75, true, 6), (77, true, 1), (78, true, 1), (79, true, 1), (81, true, 3), (82, true, 6), (83, true, 6), (84, true, 1), (85, true, 7), (86, true, 6), (87, true, 1), (88, true, 29), (89, true, 6), (90, true, 7), (91, true, 7), (92, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse25_subset r hr


end ProofLab.Erdos1011N41
