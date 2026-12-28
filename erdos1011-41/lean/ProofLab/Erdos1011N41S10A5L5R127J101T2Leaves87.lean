import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse87

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf174 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse87)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 84), (3, true, 84), (4, true, 364), (5, true, 280), (6, true, 84), (7, true, 84), (8, true, 84), (9, true, 42), (10, true, 42), (11, true, 84), (13, true, 12), (14, true, 12), (15, true, 84), (16, true, 126), (17, true, 42), (18, true, 84), (19, true, 42), (20, true, 84), (22, true, 84), (23, true, 12), (24, true, 84), (25, true, 12), (26, true, 48), (27, true, 48), (29, true, 84), (30, true, 12), (31, true, 760), (32, true, 84), (33, true, 364), (34, true, 462), (35, true, 780), (38, true, 84), (39, true, 96), (41, true, 126), (42, true, 28), (43, true, 98), (44, true, 280), (45, true, 126), (47, true, 96), (48, true, 96), (50, true, 96), (52, true, 96), (54, true, 84), (55, true, 42), (56, true, 84), (57, true, 42), (58, true, 126), (60, true, 96), (61, true, 96), (63, true, 96), (65, true, 96), (67, true, 112), (68, true, 140), (69, true, 96), (70, true, 252), (71, true, 126), (72, true, 252), (73, true, 84), (74, true, 42), (76, true, 96), (79, true, 96), (80, true, 96), (82, true, 84), (83, true, 12), (85, true, 96), (87, true, 33), (88, true, 30), (89, true, 84), (90, true, 84), (91, true, 84), (92, true, 84), (93, false, 760), (94, true, 84), (95, true, 364), (96, false, 462), (97, false, 280), (99, false, 780), (100, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse87_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf175 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse87)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 84), (3, true, 84), (4, true, 364), (5, true, 280), (6, true, 84), (7, true, 84), (8, true, 84), (9, true, 42), (10, true, 42), (11, true, 84), (12, true, 12), (14, true, 12), (15, true, 84), (16, true, 126), (17, true, 42), (18, true, 84), (19, true, 42), (20, true, 84), (21, true, 60), (22, true, 36), (24, true, 84), (25, true, 12), (26, true, 24), (27, true, 72), (28, true, 12), (29, true, 84), (31, true, 664), (32, true, 84), (33, true, 364), (34, true, 462), (36, true, 84), (37, true, 876), (40, true, 96), (41, true, 126), (42, true, 28), (43, true, 98), (44, true, 280), (45, true, 126), (46, true, 96), (49, true, 96), (51, true, 96), (53, true, 96), (54, true, 84), (55, true, 42), (56, true, 84), (57, true, 42), (58, true, 126), (59, true, 96), (62, true, 96), (64, true, 96), (66, true, 96), (67, true, 112), (68, true, 140), (69, true, 96), (70, true, 252), (71, true, 126), (72, true, 252), (73, true, 84), (74, true, 42), (75, true, 96), (77, true, 48), (78, true, 48), (81, true, 96), (84, true, 96), (86, true, 96), (87, true, 33), (88, true, 30), (89, true, 84), (90, true, 84), (91, true, 84), (92, true, 84), (93, false, 664), (94, true, 84), (95, true, 364), (96, false, 462), (97, false, 280), (99, true, 84), (100, false, 876)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse87_subset r hr


end ProofLab.Erdos1011N41
