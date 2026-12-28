import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse84

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf168 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse84)
    (cert := [(0, true, 382), (1, true, 26), (2, true, 26), (3, true, 26), (5, true, 26), (10, true, 26), (11, true, 26), (12, true, 26), (13, true, 26), (15, true, 18), (17, true, 18), (18, true, 26), (19, true, 26), (22, true, 26), (23, true, 16), (24, true, 2), (25, true, 18), (26, true, 10), (27, true, 8), (28, true, 18), (32, true, 44), (33, true, 546), (34, true, 400), (35, true, 356), (36, true, 26), (37, true, 26), (38, true, 26), (39, true, 26), (40, true, 26), (41, true, 18), (42, true, 26), (43, true, 72), (45, true, 26), (46, true, 26), (47, true, 18), (48, true, 18), (49, true, 18), (50, true, 18), (51, true, 18), (53, true, 44), (55, true, 26), (56, true, 92), (61, true, 26), (63, true, 26), (64, true, 18), (65, true, 18), (66, true, 18), (67, true, 18), (69, true, 44), (71, true, 26), (72, true, 26), (73, true, 18), (75, true, 26), (77, true, 26), (78, true, 26), (81, true, 12), (82, true, 40), (83, true, 26), (84, true, 18), (86, true, 18), (87, true, 44), (88, true, 18), (89, true, 18), (91, true, 44), (92, true, 18), (93, true, 44), (95, true, 9), (96, true, 4), (99, true, 356), (101, true, 382), (102, true, 26), (103, true, 26), (104, true, 26), (105, false, 44), (106, true, 946), (107, false, 356), (108, false, 18), (109, true, 52), (110, true, 26), (111, false, 72), (112, false, 92), (113, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse84_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf169 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse84)
    (cert := [(0, true, 138), (4, true, 10), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 22), (11, true, 22), (12, true, 22), (13, true, 20), (14, true, 2), (16, true, 2), (18, true, 11), (20, true, 11), (21, true, 11), (23, true, 2), (25, true, 2), (26, true, 2), (29, true, 2), (30, true, 6), (31, true, 18), (34, true, 148), (35, true, 116), (36, true, 22), (37, true, 22), (40, true, 22), (41, true, 2), (42, true, 11), (44, true, 11), (46, true, 11), (47, true, 10), (48, true, 2), (49, true, 2), (50, true, 2), (52, true, 2), (53, true, 24), (54, true, 11), (57, true, 22), (58, true, 138), (59, true, 22), (60, true, 11), (62, true, 11), (64, true, 2), (65, true, 2), (66, true, 2), (68, true, 2), (69, true, 24), (70, true, 1), (72, true, 32), (73, true, 2), (74, true, 11), (75, true, 11), (76, true, 11), (79, true, 11), (80, true, 22), (84, true, 2), (85, true, 2), (87, true, 24), (88, true, 2), (90, true, 2), (91, true, 24), (92, true, 2), (93, true, 20), (94, true, 4), (97, true, 1), (98, true, 10), (99, true, 138), (100, true, 22), (101, true, 138), (103, true, 22), (105, false, 24), (106, true, 148), (107, false, 116), (108, false, 10), (109, true, 44), (110, true, 22), (112, true, 182)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse84_subset r hr


end ProofLab.Erdos1011N41
