import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse206

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf412 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse206)
    (cert := [(0, true, 180), (3, true, 180), (4, true, 180), (6, true, 180), (9, true, 18), (10, true, 45), (12, true, 63), (13, true, 160), (14, true, 20), (16, true, 180), (18, true, 180), (19, true, 63), (20, true, 9), (21, true, 54), (22, true, 63), (24, true, 63), (31, true, 180), (32, true, 117), (33, true, 720), (34, true, 180), (35, true, 180), (36, true, 180), (37, true, 180), (38, true, 180), (39, true, 63), (41, true, 180), (42, true, 160), (43, true, 20), (44, true, 180), (46, true, 63), (48, true, 63), (50, true, 63), (53, true, 54), (54, true, 9), (56, true, 180), (60, true, 180), (61, true, 180), (62, true, 63), (64, true, 63), (66, true, 9), (67, true, 54), (68, true, 63), (70, true, 40), (72, true, 20), (73, true, 100), (74, true, 200), (75, true, 36), (76, true, 27), (77, true, 40), (78, true, 20), (79, true, 100), (80, true, 200), (82, true, 20), (83, true, 200), (84, true, 360), (86, true, 180), (87, true, 63), (89, true, 63), (90, true, 54), (91, true, 9), (92, true, 63), (93, true, 63), (95, true, 63), (96, true, 27), (97, true, 180), (98, true, 180), (99, true, 180), (100, true, 180), (101, true, 180), (102, true, 180), (103, true, 180), (105, true, 117), (107, false, 720), (110, true, 360), (111, true, 180), (114, true, 360)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse206_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf413 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse206)
    (cert := [(0, true, 126), (1, true, 14), (2, true, 126), (4, true, 126), (5, true, 126), (7, true, 14), (8, true, 30), (11, true, 30), (14, true, 126), (15, true, 84), (17, true, 42), (18, true, 126), (19, true, 30), (21, true, 30), (22, true, 18), (23, true, 12), (24, true, 30), (25, true, 126), (26, true, 126), (27, true, 140), (28, true, 140), (29, true, 126), (30, true, 126), (31, true, 126), (32, true, 126), (33, true, 378), (34, true, 140), (35, true, 140), (36, true, 140), (40, true, 30), (41, true, 126), (42, true, 56), (43, true, 70), (44, true, 126), (45, true, 30), (47, true, 30), (49, true, 18), (51, true, 12), (52, true, 6), (55, true, 24), (57, true, 14), (58, true, 112), (59, true, 56), (60, true, 70), (61, true, 126), (62, true, 24), (63, true, 6), (65, true, 30), (66, true, 30), (69, true, 30), (70, true, 140), (71, true, 14), (73, true, 98), (76, true, 30), (78, true, 84), (80, true, 140), (81, true, 28), (83, true, 126), (84, true, 252), (85, true, 126), (88, true, 30), (89, true, 30), (90, true, 30), (92, true, 30), (94, true, 30), (95, true, 30), (96, true, 33), (97, true, 126), (98, true, 126), (99, true, 126), (101, true, 126), (102, true, 126), (103, true, 126), (105, true, 126), (107, false, 378), (110, true, 280), (111, true, 140), (112, true, 784)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse206_subset r hr


end ProofLab.Erdos1011N41
