import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t2_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(942, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(942, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 8), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 18), (14, true, 2), (15, true, 9), (16, true, 2), (17, true, 9), (19, true, 9), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (26, true, 12), (27, true, 8), (28, true, 16), (29, true, 112), (30, true, 9), (31, true, 18), (32, true, 18), (33, true, 2), (35, true, 9), (36, true, 9), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 20), (44, true, 9), (46, true, 2), (47, true, 2), (48, true, 9), (49, true, 9), (50, true, 9), (51, true, 2), (52, true, 2), (54, true, 20), (55, true, 9), (57, true, 9), (58, true, 9), (59, true, 9), (60, true, 9), (63, true, 9), (64, true, 18), (65, true, 18), (66, true, 2), (67, true, 2), (69, true, 20), (70, true, 2), (71, true, 14), (72, true, 6), (73, true, 2), (74, true, 16), (75, true, 4), (76, true, 20), (79, true, 38), (80, true, 2), (81, true, 7), (82, true, 18), (84, true, 18), (85, true, 8), (86, true, 18), (87, true, 16), (88, true, 18), (92, true, 36), (93, false, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t2_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(942, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(942, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 10), (15, true, 1), (18, true, 1), (20, true, 1), (25, true, 2), (28, true, 10), (30, true, 1), (31, true, 2), (32, true, 2), (34, true, 1), (37, true, 1), (42, true, 2), (43, true, 8), (45, true, 1), (48, true, 2), (50, true, 1), (53, true, 2), (55, true, 1), (56, true, 1), (59, true, 2), (61, true, 1), (62, true, 2), (63, true, 1), (65, true, 2), (68, true, 2), (71, true, 2), (74, true, 2), (77, true, 2), (78, true, 4), (81, true, 1), (82, true, 2), (83, true, 2), (86, true, 2), (87, true, 10), (88, true, 2), (92, true, 4), (94, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_subset r hr


end ProofLab.Erdos1011N41
