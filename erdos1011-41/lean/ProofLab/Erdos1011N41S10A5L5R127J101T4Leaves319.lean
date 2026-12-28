import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse319

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf638 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse319)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 6), (10, true, 14), (12, true, 8), (13, true, 6), (14, true, 8), (15, true, 6), (16, true, 8), (17, true, 4), (18, true, 2), (19, true, 8), (20, true, 6), (22, true, 14), (23, true, 14), (25, true, 8), (26, true, 6), (27, true, 14), (31, true, 140), (32, true, 98), (33, true, 52), (34, true, 8), (35, true, 8), (36, true, 14), (38, true, 14), (39, true, 90), (42, true, 14), (43, true, 14), (44, true, 14), (45, true, 14), (46, true, 14), (47, true, 14), (49, true, 8), (50, true, 6), (51, true, 4), (52, true, 8), (53, true, 2), (55, true, 14), (56, true, 14), (57, true, 14), (58, true, 14), (59, true, 8), (60, true, 6), (64, true, 28), (65, true, 14), (70, true, 28), (73, true, 14), (74, true, 28), (75, true, 8), (76, true, 2), (77, true, 4), (78, true, 14), (79, true, 14), (81, true, 14), (82, true, 14), (85, true, 2), (86, true, 2), (87, true, 8), (88, true, 2), (89, true, 7), (91, true, 8), (92, true, 8), (93, true, 8), (94, true, 8), (96, false, 140), (97, true, 98), (98, true, 8), (101, false, 52), (102, true, 8), (103, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse319_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf639 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse319)
    (cert := [(0, true, 198), (2, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (9, true, 72), (11, true, 54), (12, true, 72), (13, true, 54), (15, true, 198), (16, true, 198), (19, true, 198), (21, true, 126), (24, true, 126), (25, true, 126), (28, true, 18), (29, true, 90), (30, true, 18), (31, true, 1062), (32, true, 198), (33, true, 396), (34, true, 198), (35, true, 198), (36, true, 126), (37, true, 198), (40, true, 198), (41, true, 198), (43, true, 198), (44, true, 126), (45, true, 126), (46, true, 126), (48, true, 126), (49, true, 66), (50, true, 132), (51, true, 110), (53, true, 88), (54, true, 198), (56, true, 126), (57, true, 126), (58, true, 126), (59, true, 126), (61, true, 220), (62, true, 154), (63, true, 22), (65, true, 126), (66, true, 22), (67, true, 110), (68, true, 22), (69, true, 22), (70, true, 220), (71, true, 22), (72, true, 220), (74, true, 396), (75, true, 198), (78, true, 126), (80, true, 126), (81, true, 126), (83, true, 72), (84, true, 54), (86, true, 54), (88, true, 72), (89, true, 27), (90, true, 72), (91, true, 198), (92, true, 198), (93, true, 198), (94, true, 198), (96, false, 1062), (97, true, 198), (98, true, 198), (101, false, 396), (102, true, 198), (103, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse319_subset r hr


end ProofLab.Erdos1011N41
