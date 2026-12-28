import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse158

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf316 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse158)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 6), (3, true, 10), (8, true, 10), (9, true, 10), (10, true, 4), (11, true, 10), (13, true, 10), (14, true, 10), (16, true, 6), (18, true, 6), (19, true, 10), (21, true, 10), (22, true, 10), (24, true, 6), (25, true, 6), (27, true, 6), (28, true, 4), (29, true, 2), (36, true, 10), (38, true, 50), (40, true, 10), (41, true, 84), (42, true, 6), (43, true, 64), (44, true, 74), (45, true, 10), (47, true, 10), (49, true, 6), (50, true, 6), (52, true, 6), (53, true, 6), (54, true, 10), (56, true, 10), (57, true, 10), (59, true, 6), (60, true, 6), (62, true, 4), (63, true, 2), (64, true, 6), (65, true, 20), (66, true, 6), (67, true, 10), (69, true, 10), (71, true, 10), (72, true, 20), (74, true, 10), (75, true, 2), (76, true, 4), (77, true, 6), (78, true, 4), (79, true, 2), (80, true, 6), (81, true, 6), (83, true, 1), (84, true, 4), (86, true, 10), (87, true, 4), (88, true, 10), (89, true, 10), (90, true, 10), (91, true, 10), (92, true, 10), (94, false, 50), (96, false, 84), (98, true, 94), (99, true, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse158_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf317 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse158)
    (cert := [(3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 6), (11, true, 10), (12, true, 6), (13, true, 10), (14, true, 10), (15, true, 4), (17, true, 4), (19, true, 10), (20, true, 10), (22, true, 10), (23, true, 2), (24, true, 2), (25, true, 4), (26, true, 4), (28, true, 4), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 56), (38, true, 36), (39, true, 10), (42, true, 4), (44, true, 46), (46, true, 10), (48, true, 10), (49, true, 4), (50, true, 4), (51, true, 4), (53, true, 4), (54, true, 10), (55, true, 10), (58, true, 10), (59, true, 4), (60, true, 4), (61, true, 2), (63, true, 2), (64, true, 4), (65, true, 20), (66, true, 4), (68, true, 4), (70, true, 16), (71, true, 10), (72, true, 20), (73, true, 10), (76, true, 4), (77, true, 4), (79, true, 4), (80, true, 4), (82, true, 4), (84, true, 4), (85, true, 1), (86, true, 10), (87, true, 10), (90, true, 10), (91, true, 10), (92, true, 10), (93, true, 56), (94, false, 36), (95, true, 10), (96, false, 56), (97, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse158_subset r hr


end ProofLab.Erdos1011N41
