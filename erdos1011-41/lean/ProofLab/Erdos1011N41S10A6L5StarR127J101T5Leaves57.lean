import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse57

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf114 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(774, (1 : Int))], some (1 : Int), none⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(774, (1 : Int))], some (1 : Int), none⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse57)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 10), (10, true, 12), (11, true, 12), (14, true, 12), (15, true, 10), (16, true, 12), (17, true, 2), (18, true, 8), (19, true, 12), (20, true, 6), (21, true, 4), (26, true, 12), (27, true, 10), (28, true, 12), (29, true, 12), (30, true, 12), (31, true, 12), (34, true, 12), (36, true, 336), (40, true, 22), (42, true, 22), (44, true, 22), (51, true, 22), (52, true, 2), (53, true, 12), (54, true, 8), (55, true, 10), (56, true, 12), (57, true, 6), (58, true, 12), (59, true, 4), (64, true, 10), (65, true, 12), (69, true, 44), (73, true, 44), (74, true, 22), (76, true, 44), (78, true, 22), (81, true, 2), (82, true, 2), (83, true, 18), (87, true, 12), (88, true, 10), (91, true, 22), (92, true, 12), (94, true, 10), (95, true, 11), (98, true, 12), (99, true, 12), (100, true, 12), (101, true, 12), (103, true, 12), (104, true, 36), (114, true, 12), (115, false, 336)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse57_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf115 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(774, (1 : Int))], some (1 : Int), none⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(774, (1 : Int))], some (1 : Int), none⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse57)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (8, true, 6), (9, true, 6), (12, true, 1), (13, true, 1), (15, true, 3), (16, true, 3), (20, true, 3), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (27, true, 7), (28, true, 12), (29, true, 6), (30, true, 45), (31, true, 6), (32, true, 6), (33, true, 6), (34, true, 5), (35, true, 1), (37, true, 51), (38, true, 6), (39, true, 3), (41, true, 3), (43, true, 3), (45, true, 39), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 7), (53, true, 3), (55, true, 3), (57, true, 3), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 2), (65, true, 5), (66, true, 3), (67, true, 3), (68, true, 3), (70, true, 1), (71, true, 3), (72, true, 6), (75, true, 3), (77, true, 6), (79, true, 1), (80, true, 1), (82, true, 7), (84, true, 1), (85, true, 1), (86, true, 7), (89, true, 1), (90, true, 7), (92, true, 4), (93, true, 3), (96, true, 1), (97, true, 2), (98, true, 6), (99, true, 6), (100, true, 6), (101, true, 6), (103, true, 12), (104, true, 63), (107, false, 6), (108, false, 39), (114, true, 11), (115, true, 51)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse57_subset r hr


end ProofLab.Erdos1011N41
