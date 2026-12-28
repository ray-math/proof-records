import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse157

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf314 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse157)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 6), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 4), (8, true, 10), (10, true, 10), (11, true, 10), (16, true, 6), (17, true, 6), (18, true, 10), (22, true, 10), (23, true, 10), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 4), (30, true, 2), (31, true, 10), (32, true, 74), (33, true, 50), (35, true, 6), (37, true, 54), (38, true, 64), (39, true, 10), (41, true, 10), (44, true, 6), (46, true, 6), (48, true, 6), (50, true, 6), (52, true, 10), (57, true, 10), (58, true, 10), (60, true, 6), (64, true, 6), (65, true, 4), (66, true, 2), (67, true, 6), (70, true, 20), (73, true, 6), (74, true, 10), (75, true, 10), (77, true, 10), (79, true, 20), (80, true, 10), (83, true, 2), (84, true, 4), (85, true, 6), (87, true, 4), (88, true, 2), (90, true, 6), (91, true, 6), (93, true, 1), (94, true, 4), (96, true, 10), (97, true, 4), (98, true, 10), (99, true, 10), (100, true, 10), (101, true, 10), (102, true, 10), (103, true, 74), (104, false, 50), (106, false, 74), (109, true, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse157_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf315 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse157)
    (cert := [(0, true, 60), (1, true, 60), (2, true, 60), (3, true, 60), (8, true, 60), (9, true, 60), (10, true, 60), (11, true, 60), (12, true, 60), (13, true, 60), (14, true, 50), (15, true, 16), (17, true, 16), (18, true, 60), (19, true, 30), (20, true, 20), (21, true, 60), (22, true, 50), (23, true, 60), (24, true, 10), (25, true, 40), (26, true, 16), (27, true, 16), (28, true, 16), (29, true, 8), (30, true, 8), (31, true, 60), (33, true, 16), (34, true, 60), (35, true, 16), (36, true, 1240), (40, true, 110), (42, true, 110), (43, true, 16), (45, true, 16), (47, true, 12), (49, true, 4), (51, true, 16), (52, true, 30), (53, true, 60), (54, true, 20), (55, true, 10), (56, true, 60), (57, true, 40), (58, true, 50), (59, true, 60), (61, true, 16), (62, true, 12), (63, true, 4), (65, true, 16), (68, true, 4), (69, true, 12), (71, true, 220), (72, true, 16), (76, true, 220), (78, true, 110), (79, true, 220), (81, true, 110), (82, true, 16), (86, true, 16), (87, true, 16), (89, true, 16), (92, true, 16), (94, true, 16), (95, true, 39), (98, true, 60), (99, true, 60), (100, true, 60), (101, true, 60), (102, true, 60), (104, false, 16), (106, false, 110), (108, true, 60), (109, false, 1240)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse157_subset r hr


end ProofLab.Erdos1011N41
