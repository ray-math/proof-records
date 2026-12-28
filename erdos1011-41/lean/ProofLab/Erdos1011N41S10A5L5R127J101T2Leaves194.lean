import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse194

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf388 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse194)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 40), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 2), (8, true, 34), (9, true, 6), (10, true, 14), (13, true, 2), (14, true, 4), (15, true, 8), (16, true, 14), (17, true, 6), (18, true, 8), (19, true, 8), (20, true, 6), (21, true, 14), (24, true, 14), (26, true, 14), (29, true, 6), (30, true, 8), (31, true, 98), (32, true, 8), (33, true, 88), (34, true, 8), (35, true, 132), (36, true, 14), (37, true, 90), (41, true, 8), (42, true, 40), (43, true, 98), (44, true, 8), (45, true, 6), (46, true, 14), (47, true, 14), (50, true, 14), (51, true, 14), (52, true, 14), (53, true, 14), (54, true, 14), (55, true, 32), (56, true, 14), (57, true, 6), (58, true, 8), (59, true, 14), (60, true, 14), (61, true, 14), (62, true, 26), (63, true, 2), (64, true, 14), (66, true, 18), (67, true, 10), (68, true, 14), (69, true, 28), (70, true, 8), (71, true, 6), (72, true, 14), (75, true, 2), (76, true, 8), (77, true, 4), (78, true, 14), (79, true, 14), (80, true, 14), (81, true, 7), (83, true, 8), (84, true, 8), (85, true, 8), (86, true, 8), (87, true, 98), (89, true, 8), (90, true, 132), (91, false, 88), (92, false, 32), (94, true, 8), (95, false, 132), (96, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse194_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf389 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse194)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 66), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 66), (11, true, 6), (12, true, 8), (14, true, 2), (15, true, 12), (16, true, 22), (18, true, 22), (19, true, 22), (22, true, 6), (23, true, 8), (25, true, 14), (27, true, 4), (28, true, 10), (30, true, 14), (32, true, 22), (33, true, 132), (34, true, 22), (35, true, 118), (36, true, 14), (38, true, 22), (39, true, 22), (40, true, 22), (41, true, 22), (42, true, 66), (44, true, 22), (46, true, 22), (48, true, 2), (49, true, 12), (50, true, 14), (51, true, 14), (52, true, 14), (53, true, 22), (54, true, 22), (55, true, 44), (56, true, 22), (57, true, 14), (59, true, 14), (60, true, 14), (61, true, 14), (62, true, 44), (65, true, 14), (66, true, 22), (67, true, 22), (68, true, 22), (69, true, 44), (70, true, 22), (73, true, 8), (74, true, 6), (77, true, 14), (78, true, 14), (79, true, 14), (80, true, 14), (81, true, 3), (82, true, 8), (83, true, 22), (84, true, 22), (85, true, 22), (86, true, 22), (89, true, 22), (90, true, 66), (91, false, 132), (92, false, 44), (94, true, 22), (95, false, 118), (96, true, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse194_subset r hr


end ProofLab.Erdos1011N41
