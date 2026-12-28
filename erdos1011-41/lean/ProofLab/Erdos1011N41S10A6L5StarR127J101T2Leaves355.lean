import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse355

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf710 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse355)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (9, true, 21), (10, true, 2), (12, true, 2), (13, true, 22), (15, true, 22), (16, true, 22), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (22, true, 24), (23, true, 22), (24, true, 22), (25, true, 22), (26, true, 138), (30, true, 2), (31, true, 74), (32, true, 118), (33, true, 22), (34, true, 22), (36, true, 22), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 24), (43, true, 22), (44, true, 22), (47, true, 2), (49, true, 22), (50, true, 22), (52, true, 2), (53, true, 2), (54, true, 2), (56, true, 18), (57, true, 6), (58, true, 22), (60, true, 22), (61, true, 2), (62, true, 22), (64, true, 22), (66, true, 22), (68, true, 22), (69, true, 22), (70, true, 2), (71, true, 2), (73, true, 24), (74, true, 2), (75, true, 2), (77, true, 24), (78, true, 1), (79, true, 1), (80, true, 24), (81, true, 14), (82, true, 10), (84, true, 1), (85, true, 10), (86, true, 22), (87, true, 22), (88, true, 22), (89, true, 22), (90, true, 22), (92, true, 138), (94, true, 44), (95, true, 74), (96, false, 118), (97, true, 22), (98, false, 22), (100, true, 22), (102, false, 22), (104, false, 22), (105, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse355_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf711 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse355)
    (cert := [(0, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (8, true, 8), (10, true, 2), (11, true, 2), (13, true, 8), (14, true, 8), (16, true, 8), (17, true, 2), (18, true, 2), (19, true, 2), (21, true, 2), (22, true, 10), (25, true, 8), (26, true, 68), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 2), (31, true, 70), (32, true, 62), (33, true, 8), (34, true, 8), (35, true, 24), (36, true, 8), (37, true, 8), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 10), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 32), (48, true, 2), (51, true, 2), (53, true, 2), (55, true, 2), (56, true, 2), (57, true, 8), (58, true, 8), (59, true, 8), (61, true, 2), (63, true, 8), (65, true, 8), (66, true, 8), (67, true, 16), (70, true, 2), (72, true, 2), (73, true, 10), (74, true, 2), (76, true, 2), (77, true, 10), (78, true, 2), (80, true, 10), (81, true, 6), (83, true, 4), (84, true, 1), (85, true, 3), (86, true, 8), (87, true, 8), (88, true, 8), (89, true, 8), (92, true, 68), (93, true, 16), (95, true, 70), (96, false, 62), (97, true, 16), (98, false, 8), (100, true, 8), (101, true, 8), (102, false, 32), (104, true, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse355_subset r hr


end ProofLab.Erdos1011N41
