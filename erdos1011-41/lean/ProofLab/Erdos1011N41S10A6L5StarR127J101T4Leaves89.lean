import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse89

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf178 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse89)
    (cert := [(0, true, 216), (2, true, 26), (3, true, 26), (4, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 12), (10, true, 14), (12, true, 8), (15, true, 8), (18, true, 13), (20, true, 13), (21, true, 13), (24, true, 8), (25, true, 8), (26, true, 8), (28, true, 8), (30, true, 10), (31, true, 10), (32, true, 14), (34, true, 216), (36, true, 190), (39, true, 26), (40, true, 26), (41, true, 26), (42, true, 26), (44, true, 8), (46, true, 13), (49, true, 13), (50, true, 13), (51, true, 26), (52, true, 216), (53, true, 26), (54, true, 8), (55, true, 8), (57, true, 8), (59, true, 4), (60, true, 4), (61, true, 34), (63, true, 13), (65, true, 13), (67, true, 13), (69, true, 8), (70, true, 8), (72, true, 8), (74, true, 8), (76, true, 34), (78, true, 13), (80, true, 26), (81, true, 8), (82, true, 26), (83, true, 13), (86, true, 13), (88, true, 26), (89, true, 8), (90, true, 8), (91, true, 34), (92, true, 8), (94, true, 8), (96, true, 34), (98, true, 8), (99, true, 2), (100, true, 14), (101, true, 18), (103, true, 4), (104, true, 9), (105, true, 216), (106, true, 216), (107, true, 26), (108, true, 26), (110, false, 34), (111, true, 216), (112, false, 190), (113, true, 268), (115, true, 104)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse89_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf179 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse89)
    (cert := [(0, true, 66), (1, true, 16), (2, true, 16), (5, true, 16), (6, true, 16), (8, true, 16), (10, true, 16), (11, true, 16), (13, true, 4), (14, true, 6), (16, true, 4), (17, true, 6), (18, true, 8), (19, true, 8), (22, true, 8), (23, true, 10), (25, true, 10), (27, true, 10), (29, true, 10), (30, true, 6), (31, true, 6), (32, true, 12), (33, true, 2), (34, true, 66), (35, true, 66), (36, true, 50), (37, true, 16), (38, true, 16), (43, true, 220), (45, true, 10), (47, true, 8), (48, true, 8), (50, true, 8), (51, true, 16), (53, true, 16), (54, true, 10), (56, true, 10), (58, true, 10), (60, true, 10), (62, true, 26), (64, true, 8), (66, true, 8), (68, true, 8), (69, true, 10), (71, true, 10), (73, true, 10), (75, true, 10), (77, true, 26), (78, true, 16), (79, true, 8), (81, true, 10), (83, true, 16), (84, true, 8), (85, true, 8), (86, true, 8), (87, true, 8), (89, true, 10), (90, true, 10), (91, true, 26), (93, true, 10), (95, true, 10), (97, true, 26), (98, true, 10), (102, true, 26), (103, true, 5), (104, true, 3), (105, true, 66), (106, true, 66), (107, true, 16), (108, true, 16), (109, true, 16), (110, false, 26), (111, true, 132), (112, false, 50), (113, true, 32), (114, true, 32), (118, false, 220)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse89_subset r hr


end ProofLab.Erdos1011N41
