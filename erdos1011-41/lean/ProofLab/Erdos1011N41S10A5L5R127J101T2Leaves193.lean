import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse193

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf386 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse193)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 40), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 2), (8, true, 34), (9, true, 6), (10, true, 14), (12, true, 6), (13, true, 8), (14, true, 14), (15, true, 6), (16, true, 8), (17, true, 8), (18, true, 6), (19, true, 14), (22, true, 14), (24, true, 14), (27, true, 6), (28, true, 8), (31, true, 98), (32, true, 8), (33, true, 88), (34, true, 132), (35, true, 8), (36, true, 14), (37, true, 90), (41, true, 8), (42, true, 40), (43, true, 98), (44, true, 8), (45, true, 6), (46, true, 14), (47, true, 14), (48, true, 14), (51, true, 14), (52, true, 14), (53, true, 14), (54, true, 14), (55, true, 32), (56, true, 14), (57, true, 14), (58, true, 2), (59, true, 4), (60, true, 8), (61, true, 14), (62, true, 14), (63, true, 26), (64, true, 2), (65, true, 14), (68, true, 18), (69, true, 10), (70, true, 14), (71, true, 28), (72, true, 8), (73, true, 6), (74, true, 14), (75, true, 14), (76, true, 14), (79, true, 2), (80, true, 4), (81, true, 8), (82, true, 14), (83, true, 7), (85, true, 8), (86, true, 8), (87, true, 8), (88, true, 8), (89, true, 98), (91, true, 8), (92, true, 132), (93, false, 88), (94, false, 32), (96, false, 132), (97, true, 8), (98, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse193_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf387 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse193)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 66), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 66), (11, true, 14), (13, true, 14), (14, true, 22), (16, true, 22), (17, true, 22), (20, true, 6), (21, true, 8), (23, true, 14), (25, true, 8), (26, true, 6), (29, true, 2), (30, true, 12), (32, true, 22), (33, true, 132), (34, true, 118), (35, true, 22), (36, true, 14), (38, true, 22), (39, true, 22), (40, true, 22), (41, true, 22), (42, true, 66), (44, true, 22), (46, true, 22), (47, true, 14), (49, true, 10), (50, true, 4), (51, true, 14), (52, true, 14), (53, true, 22), (54, true, 22), (55, true, 44), (56, true, 22), (57, true, 14), (60, true, 14), (61, true, 14), (62, true, 14), (63, true, 44), (66, true, 2), (67, true, 12), (68, true, 22), (69, true, 22), (70, true, 22), (71, true, 44), (72, true, 22), (74, true, 14), (75, true, 14), (77, true, 6), (78, true, 8), (80, true, 14), (82, true, 14), (83, true, 3), (84, true, 8), (85, true, 22), (86, true, 22), (87, true, 22), (88, true, 22), (91, true, 22), (92, true, 66), (93, false, 132), (94, false, 44), (96, false, 118), (97, true, 22), (98, true, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse193_subset r hr


end ProofLab.Erdos1011N41
