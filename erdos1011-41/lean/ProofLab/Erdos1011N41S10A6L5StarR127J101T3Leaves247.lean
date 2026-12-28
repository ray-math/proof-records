import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse247

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf494 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse247)
    (cert := [(0, true, 220), (1, true, 26), (3, true, 26), (4, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 26), (10, true, 6), (12, true, 4), (13, true, 2), (14, true, 26), (15, true, 26), (17, true, 26), (19, true, 6), (21, true, 6), (23, true, 6), (24, true, 6), (25, true, 2), (26, true, 22), (27, true, 8), (28, true, 220), (29, true, 220), (30, true, 194), (31, true, 26), (33, true, 26), (34, true, 104), (35, true, 6), (36, true, 26), (41, true, 26), (42, true, 78), (44, true, 26), (45, true, 26), (46, true, 6), (48, true, 6), (50, true, 6), (51, true, 6), (52, true, 32), (54, true, 26), (56, true, 26), (57, true, 26), (58, true, 6), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 32), (64, true, 26), (65, true, 26), (66, true, 6), (68, true, 26), (70, true, 26), (71, true, 26), (72, true, 52), (74, true, 26), (75, true, 6), (76, true, 6), (77, true, 32), (79, true, 6), (81, true, 6), (82, true, 32), (84, true, 6), (85, true, 32), (87, true, 20), (88, true, 12), (89, true, 3), (90, true, 10), (92, true, 220), (94, true, 220), (95, true, 26), (96, true, 26), (98, true, 440), (99, true, 26), (100, false, 194), (101, true, 26), (105, true, 104), (106, true, 52), (108, false, 104)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse247_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf495 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse247)
    (cert := [(0, true, 20), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (14, true, 1), (16, true, 1), (18, true, 1), (20, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (27, true, 4), (28, true, 60), (29, true, 22), (30, true, 20), (31, true, 2), (32, true, 1), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 1), (37, true, 1), (38, true, 40), (39, true, 38), (40, true, 1), (43, true, 1), (44, true, 2), (47, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (53, true, 4), (54, true, 1), (55, true, 1), (57, true, 1), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 4), (63, true, 1), (64, true, 2), (67, true, 2), (68, true, 1), (69, true, 2), (72, true, 1), (73, true, 2), (75, true, 2), (76, true, 2), (78, true, 4), (79, true, 2), (80, true, 2), (83, true, 4), (84, true, 2), (85, true, 4), (86, true, 4), (91, true, 1), (92, true, 22), (93, true, 2), (94, true, 22), (96, true, 2), (97, true, 2), (98, true, 82), (99, true, 3), (100, false, 20), (101, true, 2), (105, true, 2), (106, true, 2), (107, true, 41), (110, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse247_subset r hr


end ProofLab.Erdos1011N41
