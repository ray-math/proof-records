import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse45

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf90 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(901, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(933, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(901, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(933, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse45)
    (cert := [(0, true, 8), (1, true, 8), (3, true, 8), (5, true, 8), (6, true, 8), (8, true, 8), (10, true, 8), (12, true, 3), (13, true, 4), (14, true, 4), (15, true, 2), (16, true, 1), (17, true, 3), (18, true, 3), (19, true, 3), (21, true, 3), (22, true, 5), (23, true, 6), (24, true, 4), (25, true, 8), (26, true, 54), (27, true, 4), (28, true, 4), (29, true, 4), (31, true, 15), (32, true, 7), (35, true, 3), (36, true, 8), (38, true, 3), (39, true, 3), (40, true, 3), (42, true, 3), (43, true, 11), (44, true, 4), (45, true, 8), (46, true, 3), (47, true, 8), (48, true, 3), (49, true, 4), (50, true, 4), (51, true, 3), (52, true, 5), (53, true, 4), (54, true, 8), (55, true, 4), (56, true, 3), (58, true, 3), (59, true, 11), (60, true, 3), (62, true, 3), (63, true, 11), (64, true, 3), (66, true, 4), (67, true, 2), (68, true, 5), (69, true, 6), (70, true, 5), (72, true, 11), (73, true, 4), (74, true, 4), (75, true, 8), (76, true, 3), (77, true, 1), (78, true, 5), (79, true, 8), (80, true, 8), (82, true, 8), (83, true, 8), (84, true, 8), (85, false, 54), (86, true, 19), (87, false, 3), (90, false, 3), (91, true, 15), (92, true, 4), (93, false, 7), (94, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse45_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf91 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(901, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(933, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(901, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(933, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse45)
    (cert := [(0, true, 1), (1, true, 2), (2, true, 1), (3, true, 2), (4, true, 1), (5, true, 2), (6, true, 1), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 2), (24, true, 1), (25, true, 2), (26, true, 16), (27, true, 1), (30, true, 1), (33, true, 2), (34, true, 2), (35, true, 1), (37, true, 7), (38, true, 1), (39, true, 1), (41, true, 1), (42, true, 1), (43, true, 3), (44, true, 1), (47, true, 2), (48, true, 1), (49, true, 1), (50, true, 1), (52, true, 2), (53, true, 1), (54, true, 2), (55, true, 1), (57, true, 1), (58, true, 1), (59, true, 3), (61, true, 1), (62, true, 1), (63, true, 3), (65, true, 1), (68, true, 3), (71, true, 3), (72, true, 3), (73, true, 1), (74, true, 1), (75, true, 2), (76, true, 1), (79, true, 2), (80, true, 2), (81, true, 1), (82, true, 1), (83, true, 2), (84, true, 2), (85, false, 16), (86, true, 2), (87, false, 1), (90, false, 1), (93, true, 4), (94, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse45_subset r hr


end ProofLab.Erdos1011N41
