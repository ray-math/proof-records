import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse276

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf552 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse276)
    (cert := [(0, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 10), (13, true, 12), (14, true, 12), (17, true, 12), (18, true, 6), (19, true, 4), (20, true, 12), (21, true, 2), (22, true, 8), (23, true, 12), (24, true, 10), (29, true, 8), (30, true, 2), (31, true, 12), (32, true, 12), (33, true, 12), (34, true, 12), (36, true, 12), (39, true, 12), (41, true, 324), (45, true, 22), (47, true, 22), (49, true, 22), (56, true, 22), (58, true, 6), (59, true, 12), (60, true, 4), (61, true, 10), (62, true, 12), (64, true, 2), (65, true, 12), (66, true, 8), (71, true, 10), (72, true, 12), (75, true, 44), (79, true, 44), (81, true, 22), (84, true, 44), (85, true, 12), (86, true, 10), (89, true, 12), (91, true, 10), (95, true, 22), (97, true, 4), (99, true, 12), (100, true, 6), (102, true, 22), (103, true, 11), (105, true, 12), (106, true, 12), (107, true, 12), (108, true, 12), (111, true, 36), (116, true, 12), (117, true, 12), (118, false, 324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse276_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf553 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse276)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 8), (12, true, 2), (15, true, 2), (16, true, 2), (19, true, 1), (21, true, 1), (23, true, 1), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (31, true, 4), (32, true, 22), (33, true, 2), (34, true, 50), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (40, true, 2), (42, true, 60), (43, true, 10), (44, true, 1), (46, true, 1), (48, true, 1), (50, true, 48), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 4), (57, true, 10), (60, true, 1), (63, true, 1), (66, true, 1), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 4), (73, true, 1), (74, true, 2), (76, true, 2), (77, true, 1), (78, true, 1), (80, true, 1), (82, true, 2), (83, true, 1), (87, true, 2), (88, true, 2), (90, true, 4), (92, true, 2), (93, true, 2), (94, true, 4), (96, true, 2), (98, true, 4), (101, true, 4), (104, true, 1), (105, true, 2), (106, true, 2), (107, true, 2), (108, true, 2), (110, true, 2), (111, true, 74), (114, false, 10), (115, false, 48), (116, true, 4), (117, true, 2), (118, true, 60), (119, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse276_subset r hr


end ProofLab.Erdos1011N41
