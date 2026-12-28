import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse196

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf392 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse196)
    (cert := [(2, true, 10), (4, true, 30), (5, true, 160), (6, true, 30), (7, true, 20), (9, true, 20), (11, true, 30), (12, true, 10), (13, true, 30), (14, true, 30), (15, true, 30), (16, true, 160), (18, true, 8), (20, true, 8), (21, true, 30), (23, true, 30), (24, true, 30), (25, true, 8), (27, true, 8), (29, true, 8), (31, true, 8), (34, true, 22), (35, true, 250), (36, true, 30), (40, true, 30), (41, true, 8), (43, true, 30), (44, true, 160), (45, true, 30), (46, true, 30), (47, true, 30), (48, true, 8), (50, true, 6), (51, true, 2), (53, true, 4), (54, true, 4), (55, true, 8), (57, true, 30), (58, true, 30), (59, true, 160), (60, true, 30), (62, true, 30), (63, true, 130), (64, true, 30), (65, true, 8), (66, true, 8), (68, true, 8), (70, true, 2), (71, true, 6), (72, true, 60), (74, true, 8), (76, true, 60), (78, true, 30), (80, true, 60), (81, true, 30), (83, true, 6), (84, true, 2), (85, true, 8), (86, true, 8), (87, true, 8), (88, true, 8), (91, true, 8), (92, true, 7), (93, true, 20), (94, true, 30), (95, true, 30), (97, true, 30), (98, true, 30), (101, true, 22), (102, true, 190), (103, false, 250), (104, false, 130), (106, true, 30), (107, true, 30), (108, true, 220)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse196_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf393 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse196)
    (cert := [(0, true, 14), (1, true, 14), (3, true, 14), (5, true, 42), (8, true, 14), (10, true, 14), (11, true, 14), (12, true, 14), (14, true, 14), (15, true, 14), (17, true, 2), (18, true, 2), (19, true, 4), (21, true, 14), (22, true, 14), (24, true, 14), (25, true, 4), (26, true, 4), (28, true, 4), (30, true, 4), (32, true, 14), (33, true, 56), (34, true, 14), (35, true, 56), (37, true, 14), (38, true, 56), (39, true, 14), (42, true, 4), (43, true, 14), (45, true, 14), (46, true, 14), (47, true, 14), (49, true, 4), (51, true, 4), (52, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (61, true, 14), (62, true, 14), (63, true, 42), (64, true, 14), (65, true, 4), (67, true, 4), (69, true, 4), (70, true, 4), (72, true, 14), (73, true, 14), (75, true, 4), (77, true, 28), (79, true, 14), (80, true, 28), (82, true, 14), (84, true, 4), (85, true, 4), (86, true, 4), (87, true, 4), (89, true, 2), (90, true, 2), (91, true, 4), (92, true, 3), (93, true, 14), (94, true, 14), (95, true, 14), (96, true, 14), (97, true, 14), (98, true, 14), (99, true, 14), (100, true, 56), (101, true, 14), (102, true, 14), (103, false, 56), (104, false, 42), (105, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse196_subset r hr


end ProofLab.Erdos1011N41
