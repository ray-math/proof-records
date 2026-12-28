import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse271

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf542 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(774, (1 : Int))], some (1 : Int), none⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(774, (1 : Int))], some (1 : Int), none⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse271)
    (cert := [(2, true, 45), (4, true, 45), (5, true, 45), (6, true, 45), (7, true, 45), (8, true, 330), (9, true, 24), (10, true, 21), (11, true, 45), (12, true, 45), (15, true, 4), (16, true, 4), (17, true, 45), (19, true, 21), (20, true, 21), (21, true, 21), (22, true, 24), (23, true, 21), (24, true, 45), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 4), (31, true, 70), (32, true, 131), (33, true, 45), (34, true, 349), (35, true, 45), (36, true, 330), (37, true, 611), (38, true, 285), (39, true, 285), (41, true, 4), (43, true, 86), (44, true, 66), (45, true, 66), (46, true, 66), (48, true, 304), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 70), (55, true, 21), (56, true, 45), (58, true, 21), (60, true, 45), (62, true, 66), (64, true, 4), (65, true, 4), (66, true, 4), (67, true, 4), (68, true, 41), (69, true, 29), (70, true, 24), (71, true, 108), (72, true, 4), (73, true, 132), (74, true, 3), (75, true, 63), (76, true, 132), (78, true, 66), (80, true, 4), (81, true, 4), (83, true, 70), (85, true, 4), (86, true, 4), (87, true, 37), (88, true, 33), (91, true, 4), (92, true, 70), (95, true, 70), (97, true, 4), (98, true, 29), (99, true, 45), (100, true, 45), (101, true, 45), (103, true, 45), (104, true, 45), (106, true, 375), (107, true, 525), (108, true, 611), (109, false, 285), (110, false, 86), (111, false, 304), (117, false, 285)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse271_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf543 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(774, (1 : Int))], some (1 : Int), none⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(774, (1 : Int))], some (1 : Int), none⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse271)
    (cert := [(0, true, 12), (1, true, 12), (3, true, 12), (4, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (10, true, 10), (13, true, 12), (14, true, 12), (17, true, 12), (18, true, 10), (20, true, 12), (21, true, 2), (22, true, 8), (23, true, 12), (24, true, 6), (25, true, 4), (30, true, 12), (31, true, 10), (32, true, 12), (33, true, 12), (34, true, 12), (35, true, 12), (40, true, 12), (42, true, 336), (44, true, 22), (45, true, 22), (47, true, 22), (54, true, 22), (55, true, 2), (56, true, 12), (57, true, 8), (58, true, 10), (59, true, 12), (61, true, 6), (62, true, 12), (63, true, 4), (68, true, 10), (69, true, 12), (71, true, 44), (73, true, 44), (75, true, 22), (77, true, 44), (79, true, 22), (82, true, 2), (83, true, 2), (84, true, 18), (89, true, 12), (90, true, 10), (93, true, 22), (94, true, 12), (96, true, 10), (98, true, 11), (99, true, 12), (101, true, 12), (102, true, 12), (103, true, 12), (106, true, 12), (107, true, 36), (117, true, 12), (118, false, 336)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse271_subset r hr


end ProofLab.Erdos1011N41
