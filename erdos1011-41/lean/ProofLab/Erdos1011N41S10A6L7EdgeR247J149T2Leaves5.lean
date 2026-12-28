import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5)
    (cert := [(0, true, 9), (1, true, 9), (3, true, 67), (5, true, 2), (6, true, 9), (8, true, 44), (9, true, 9), (10, true, 28), (11, true, 9), (12, true, 7), (13, true, 2), (14, true, 46), (16, true, 9), (17, true, 9), (18, true, 9), (19, true, 9), (20, true, 9), (21, true, 67), (23, true, 18), (26, true, 18), (28, true, 18), (33, true, 9), (34, true, 9), (35, true, 9), (36, true, 145), (38, true, 18), (42, true, 18), (45, true, 18), (50, true, 18), (52, true, 13), (53, true, 5), (55, true, 67), (56, true, 67), (58, true, 36), (62, true, 18), (64, true, 18), (66, true, 10), (67, true, 26), (68, true, 37), (69, true, 12), (70, true, 6), (71, true, 30), (73, true, 6), (74, true, 21), (79, true, 18), (81, true, 9), (82, true, 9), (84, true, 9), (85, true, 9), (86, true, 18), (88, true, 36), (94, true, 9), (95, true, 9), (96, true, 9), (98, true, 9), (99, true, 9), (100, true, 9), (101, false, 39), (102, true, 134), (103, false, 55), (104, false, 145)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 30), (4, true, 20), (5, true, 20), (7, true, 10), (9, true, 20), (10, true, 10), (11, true, 20), (14, true, 20), (15, true, 14), (16, true, 20), (17, true, 20), (19, true, 20), (20, true, 20), (21, true, 30), (22, true, 1), (23, true, 20), (24, true, 1), (25, true, 10), (26, true, 10), (27, true, 20), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (33, true, 2), (34, true, 19), (35, true, 19), (37, true, 20), (38, true, 20), (39, true, 112), (40, true, 1), (41, true, 50), (42, true, 20), (43, true, 10), (44, true, 10), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (51, true, 21), (53, true, 20), (54, true, 1), (55, true, 20), (56, true, 20), (57, true, 1), (59, true, 40), (60, true, 1), (61, true, 1), (63, true, 21), (64, true, 10), (65, true, 10), (67, true, 40), (69, true, 20), (72, true, 10), (73, true, 30), (74, true, 10), (75, true, 1), (76, true, 1), (77, true, 19), (78, true, 2), (80, true, 1), (81, true, 18), (82, true, 3), (83, true, 1), (85, true, 21), (87, true, 21), (89, true, 41), (90, true, 1), (91, true, 1), (92, true, 1), (93, true, 1), (94, true, 9), (95, true, 20), (97, true, 20), (98, true, 5), (99, true, 20), (100, true, 19), (101, false, 30), (102, true, 40), (103, false, 20), (104, true, 20), (105, false, 50), (106, false, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_subset r hr


end ProofLab.Erdos1011N41
