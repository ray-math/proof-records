import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse400

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf800 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse400)
    (cert := [(0, true, 60), (1, true, 60), (2, true, 60), (4, true, 60), (10, true, 60), (11, true, 60), (12, true, 60), (13, true, 60), (14, true, 60), (15, true, 60), (16, true, 50), (17, true, 16), (19, true, 16), (21, true, 50), (22, true, 60), (23, true, 10), (24, true, 60), (25, true, 40), (26, true, 30), (27, true, 60), (28, true, 20), (29, true, 16), (32, true, 16), (35, true, 16), (36, true, 4), (37, true, 12), (39, true, 16), (40, true, 60), (41, true, 60), (44, true, 16), (46, true, 10), (47, true, 60), (48, true, 40), (49, true, 50), (50, true, 60), (52, true, 30), (53, true, 60), (54, true, 20), (56, true, 16), (57, true, 16), (60, true, 16), (61, true, 8), (63, true, 8), (64, true, 1290), (67, true, 110), (69, true, 110), (71, true, 110), (72, true, 12), (74, true, 4), (75, true, 16), (77, true, 16), (80, true, 16), (82, true, 220), (83, true, 16), (86, true, 220), (88, true, 110), (90, true, 220), (91, true, 60), (92, true, 50), (93, true, 16), (97, true, 16), (98, true, 12), (99, true, 4), (102, true, 16), (104, true, 16), (107, true, 16), (108, true, 39), (111, true, 60), (112, true, 60), (113, true, 60), (114, true, 60), (117, true, 120), (118, false, 16), (122, false, 1290)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse400_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf801 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse400)
    (cert := [(0, true, 10), (3, true, 10), (4, true, 10), (5, true, 6), (6, true, 10), (7, true, 74), (8, true, 4), (9, true, 10), (10, true, 10), (12, true, 10), (13, true, 10), (18, true, 6), (19, true, 2), (20, true, 4), (21, true, 10), (23, true, 10), (28, true, 10), (30, true, 6), (31, true, 4), (33, true, 2), (34, true, 6), (38, true, 6), (39, true, 124), (40, true, 10), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 6), (45, true, 64), (51, true, 10), (52, true, 10), (54, true, 24), (55, true, 6), (58, true, 6), (59, true, 6), (62, true, 6), (65, true, 10), (66, true, 10), (68, true, 10), (70, true, 10), (73, true, 6), (76, true, 6), (78, true, 6), (79, true, 6), (81, true, 20), (84, true, 6), (85, true, 20), (87, true, 10), (89, true, 20), (91, true, 10), (94, true, 2), (95, true, 4), (96, true, 6), (100, true, 2), (101, true, 4), (103, true, 6), (105, true, 6), (106, true, 1), (107, true, 4), (109, true, 10), (110, true, 10), (111, true, 4), (112, true, 10), (113, true, 10), (114, true, 10), (117, true, 30), (118, false, 124), (120, true, 10), (121, true, 24), (122, true, 10), (123, false, 74)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse400_subset r hr


end ProofLab.Erdos1011N41
