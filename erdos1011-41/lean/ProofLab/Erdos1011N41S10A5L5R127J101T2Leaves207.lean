import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse207

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf414 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse207)
    (cert := [(1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 6), (7, true, 16), (9, true, 22), (10, true, 22), (11, true, 10), (12, true, 4), (14, true, 14), (16, true, 22), (17, true, 16), (18, true, 6), (19, true, 22), (20, true, 14), (24, true, 14), (25, true, 2), (26, true, 12), (27, true, 6), (28, true, 8), (30, true, 22), (31, true, 22), (32, true, 132), (33, true, 22), (34, true, 44), (35, true, 140), (38, true, 14), (40, true, 66), (41, true, 22), (42, true, 22), (44, true, 14), (45, true, 6), (46, true, 8), (48, true, 14), (50, true, 14), (52, true, 22), (53, true, 22), (54, true, 22), (57, true, 14), (58, true, 8), (59, true, 6), (61, true, 14), (63, true, 14), (65, true, 22), (66, true, 22), (67, true, 14), (69, true, 44), (70, true, 22), (72, true, 44), (73, true, 22), (77, true, 14), (79, true, 14), (80, true, 6), (81, true, 8), (83, true, 14), (85, true, 14), (87, true, 3), (88, true, 8), (89, true, 22), (90, true, 22), (91, true, 22), (92, true, 22), (93, true, 22), (94, true, 22), (95, true, 22), (97, true, 22), (98, true, 44), (99, true, 22), (101, false, 44), (102, false, 132), (103, false, 140)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse207_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf415 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse207)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (4, true, 22), (5, true, 22), (7, true, 22), (8, true, 22), (10, true, 22), (12, true, 6), (13, true, 8), (15, true, 14), (16, true, 22), (17, true, 22), (19, true, 22), (21, true, 14), (22, true, 4), (23, true, 2), (24, true, 8), (26, true, 14), (29, true, 14), (30, true, 22), (31, true, 22), (32, true, 110), (34, true, 22), (36, true, 22), (37, true, 140), (39, true, 14), (40, true, 44), (41, true, 22), (42, true, 22), (43, true, 14), (47, true, 14), (49, true, 14), (51, true, 14), (52, true, 22), (53, true, 22), (55, true, 22), (56, true, 14), (60, true, 14), (62, true, 14), (64, true, 14), (65, true, 22), (66, true, 22), (67, true, 8), (68, true, 6), (69, true, 44), (70, true, 22), (71, true, 22), (72, true, 22), (73, true, 22), (74, true, 4), (75, true, 2), (76, true, 8), (78, true, 14), (82, true, 14), (84, true, 14), (86, true, 14), (87, true, 3), (88, true, 8), (90, true, 22), (91, true, 22), (92, true, 22), (93, true, 22), (94, true, 22), (95, true, 22), (97, true, 22), (98, true, 22), (101, false, 22), (102, false, 110), (103, true, 22), (104, false, 140)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse207_subset r hr


end ProofLab.Erdos1011N41
