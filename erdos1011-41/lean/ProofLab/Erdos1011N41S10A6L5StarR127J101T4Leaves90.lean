import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse90

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf180 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse90)
    (cert := [(0, true, 188), (1, true, 26), (2, true, 26), (3, true, 26), (5, true, 26), (6, true, 26), (7, true, 104), (8, true, 26), (9, true, 6), (11, true, 4), (12, true, 2), (14, true, 26), (15, true, 26), (17, true, 26), (18, true, 6), (20, true, 6), (22, true, 6), (23, true, 6), (24, true, 2), (25, true, 22), (26, true, 8), (27, true, 188), (29, true, 162), (30, true, 26), (32, true, 182), (33, true, 78), (34, true, 78), (36, true, 6), (37, true, 26), (39, true, 26), (41, true, 26), (42, true, 26), (43, true, 188), (44, true, 26), (45, true, 6), (47, true, 6), (49, true, 6), (50, true, 6), (51, true, 32), (54, true, 26), (56, true, 26), (58, true, 26), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 32), (64, true, 26), (65, true, 26), (66, true, 6), (69, true, 52), (71, true, 26), (73, true, 52), (75, true, 26), (76, true, 6), (77, true, 6), (78, true, 32), (80, true, 6), (82, true, 6), (83, true, 32), (85, true, 6), (87, true, 20), (88, true, 12), (89, true, 3), (90, true, 10), (92, true, 188), (94, true, 188), (95, true, 26), (96, true, 26), (97, false, 32), (98, true, 188), (99, false, 162), (100, true, 240), (101, true, 26), (105, true, 182), (106, false, 78), (107, false, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse90_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf181 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse90)
    (cert := [(0, true, 18), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (13, true, 1), (15, true, 1), (16, true, 1), (19, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (26, true, 4), (27, true, 56), (28, true, 18), (29, true, 16), (30, true, 2), (31, true, 2), (32, true, 2), (35, true, 2), (36, true, 2), (37, true, 1), (38, true, 38), (39, true, 1), (40, true, 1), (42, true, 2), (44, true, 40), (46, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (52, true, 4), (53, true, 1), (55, true, 1), (57, true, 1), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 4), (64, true, 2), (65, true, 1), (67, true, 2), (68, true, 1), (70, true, 2), (72, true, 1), (74, true, 2), (76, true, 2), (77, true, 2), (79, true, 4), (80, true, 2), (81, true, 2), (84, true, 4), (85, true, 2), (86, true, 4), (91, true, 1), (92, true, 18), (93, true, 2), (94, true, 18), (96, true, 2), (97, false, 4), (98, true, 74), (99, false, 16), (100, true, 42), (101, true, 4), (105, true, 2), (107, true, 2), (108, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse90_subset r hr


end ProofLab.Erdos1011N41
