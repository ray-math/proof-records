import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse29

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf58 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse29)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 10), (7, true, 6), (8, true, 4), (9, true, 12), (10, true, 11), (11, true, 11), (12, true, 11), (13, true, 6), (14, true, 10), (15, true, 16), (16, true, 6), (17, true, 10), (18, true, 16), (20, true, 22), (21, true, 22), (22, true, 11), (23, true, 22), (24, true, 22), (25, true, 138), (28, true, 16), (29, true, 11), (30, true, 11), (31, true, 22), (32, true, 11), (33, true, 22), (34, true, 11), (35, true, 16), (37, true, 16), (39, true, 16), (41, true, 16), (42, true, 11), (43, true, 11), (44, true, 11), (46, true, 2), (47, true, 14), (49, true, 16), (51, true, 16), (53, true, 16), (54, true, 22), (55, true, 11), (56, true, 16), (57, true, 22), (58, true, 11), (59, true, 22), (60, true, 11), (61, true, 16), (62, true, 2), (63, true, 6), (64, true, 8), (66, true, 16), (68, true, 16), (71, true, 16), (72, true, 5), (73, true, 6), (75, true, 22), (76, true, 22), (77, true, 22), (78, true, 22), (79, true, 22), (82, true, 22), (83, true, 22), (86, true, 11), (87, true, 55), (93, true, 44), (94, false, 138)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse29_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf59 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse29)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 4), (9, true, 4), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 2), (14, true, 2), (15, true, 4), (16, true, 4), (18, true, 2), (19, true, 2), (20, true, 10), (21, true, 6), (22, true, 5), (23, true, 10), (24, true, 10), (26, true, 10), (27, true, 4), (29, true, 5), (30, true, 5), (31, true, 10), (32, true, 5), (33, true, 10), (34, true, 5), (35, true, 4), (36, true, 4), (38, true, 4), (40, true, 4), (42, true, 5), (43, true, 5), (44, true, 5), (45, true, 2), (46, true, 2), (48, true, 4), (50, true, 4), (52, true, 4), (54, true, 10), (55, true, 5), (56, true, 4), (57, true, 10), (58, true, 5), (59, true, 10), (60, true, 5), (61, true, 4), (64, true, 4), (65, true, 4), (67, true, 4), (69, true, 2), (70, true, 2), (73, true, 4), (74, true, 1), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 10), (79, true, 10), (82, true, 10), (83, true, 6), (86, true, 5), (87, true, 25), (93, true, 20), (94, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse29_subset r hr


end ProofLab.Erdos1011N41
