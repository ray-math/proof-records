import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse74

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf148 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse74)
    (cert := [(0, true, 7), (1, true, 7), (3, true, 22), (4, true, 15), (5, true, 7), (8, true, 7), (9, true, 7), (11, true, 7), (12, true, 6), (13, true, 1), (15, true, 2), (16, true, 6), (17, true, 1), (18, true, 7), (20, true, 5), (21, true, 3), (22, true, 8), (23, true, 7), (24, true, 1), (25, true, 5), (26, true, 3), (28, true, 1), (29, true, 7), (30, true, 7), (31, true, 1), (33, true, 3), (34, true, 5), (36, true, 95), (37, true, 25), (38, true, 33), (40, true, 7), (41, true, 7), (42, true, 22), (43, true, 7), (44, true, 8), (46, true, 2), (47, true, 6), (48, true, 7), (49, true, 1), (51, true, 8), (52, true, 8), (54, true, 8), (56, true, 8), (57, true, 8), (59, true, 8), (60, true, 8), (62, true, 15), (64, true, 8), (65, true, 8), (67, true, 8), (69, true, 8), (70, true, 8), (71, true, 16), (73, true, 8), (76, true, 2), (77, true, 14), (79, true, 3), (80, true, 5), (82, true, 16), (84, true, 8), (85, true, 8), (86, true, 8), (87, true, 8), (88, true, 8), (90, true, 7), (91, true, 1), (92, true, 4), (93, true, 7), (94, true, 7), (95, true, 7), (97, true, 7), (98, true, 7), (99, false, 95), (100, false, 25), (101, true, 7), (102, true, 29), (103, true, 7), (104, false, 15), (105, false, 33)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse74_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf149 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse74)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (4, true, 4), (6, true, 2), (7, true, 10), (8, true, 6), (9, true, 6), (10, true, 4), (11, true, 6), (14, true, 6), (19, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (26, true, 6), (27, true, 6), (32, true, 6), (35, true, 6), (36, true, 18), (37, true, 64), (39, true, 24), (40, true, 6), (41, true, 6), (42, true, 10), (43, true, 6), (45, true, 6), (47, true, 6), (49, true, 6), (50, true, 18), (53, true, 6), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 2), (59, true, 4), (61, true, 6), (62, true, 4), (63, true, 6), (66, true, 6), (68, true, 6), (69, true, 6), (70, true, 6), (72, true, 12), (74, true, 6), (75, true, 6), (76, true, 6), (78, true, 6), (81, true, 12), (83, true, 6), (85, true, 6), (86, true, 6), (87, true, 6), (88, true, 6), (89, true, 6), (92, true, 3), (93, true, 6), (95, true, 6), (96, true, 6), (97, true, 6), (98, true, 6), (99, false, 18), (100, false, 64), (101, true, 6), (102, true, 16), (103, true, 6), (104, false, 4), (105, true, 24), (106, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse74_subset r hr


end ProofLab.Erdos1011N41
