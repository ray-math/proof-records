import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse197

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf394 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse197)
    (cert := [(0, true, 22), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (15, true, 1), (17, true, 1), (20, true, 1), (22, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (30, true, 4), (31, true, 62), (32, true, 22), (33, true, 20), (34, true, 2), (35, true, 2), (36, true, 2), (38, true, 1), (39, true, 40), (42, true, 1), (45, true, 1), (46, true, 2), (47, true, 42), (49, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (56, true, 4), (57, true, 1), (59, true, 1), (61, true, 1), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 4), (68, true, 1), (70, true, 2), (72, true, 2), (74, true, 1), (75, true, 2), (77, true, 1), (78, true, 2), (79, true, 2), (80, true, 2), (83, true, 4), (84, true, 2), (85, true, 2), (88, true, 4), (89, true, 2), (90, true, 4), (91, true, 4), (97, true, 1), (98, true, 22), (99, true, 20), (100, true, 2), (101, true, 2), (102, true, 84), (104, true, 44), (105, false, 20), (109, true, 2), (110, true, 2), (111, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse197_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf395 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse197)
    (cert := [(0, true, 170), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 18), (11, true, 4), (13, true, 2), (14, true, 2), (16, true, 22), (18, true, 22), (19, true, 22), (21, true, 4), (23, true, 4), (25, true, 4), (27, true, 4), (28, true, 6), (29, true, 20), (32, true, 170), (33, true, 148), (34, true, 66), (35, true, 22), (36, true, 4), (37, true, 22), (40, true, 22), (41, true, 170), (43, true, 22), (44, true, 44), (46, true, 22), (48, true, 4), (50, true, 4), (52, true, 4), (54, true, 4), (55, true, 26), (58, true, 22), (60, true, 22), (61, true, 22), (62, true, 4), (63, true, 4), (64, true, 4), (65, true, 4), (66, true, 26), (67, true, 22), (69, true, 22), (71, true, 4), (73, true, 22), (75, true, 22), (76, true, 22), (77, true, 44), (79, true, 4), (81, true, 4), (82, true, 26), (84, true, 4), (86, true, 4), (87, true, 26), (89, true, 4), (90, true, 26), (92, true, 10), (93, true, 4), (94, true, 12), (95, true, 2), (96, true, 9), (98, true, 148), (99, true, 170), (100, true, 22), (101, true, 22), (102, true, 170), (104, true, 22), (105, false, 148), (108, false, 22), (109, true, 22), (110, true, 66), (111, true, 192), (112, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse197_subset r hr


end ProofLab.Erdos1011N41
