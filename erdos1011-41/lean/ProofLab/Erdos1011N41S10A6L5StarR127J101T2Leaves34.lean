import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse34

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf68 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse34)
    (cert := [(0, true, 8), (1, true, 8), (3, true, 8), (4, true, 8), (5, true, 4), (6, true, 8), (7, true, 4), (8, true, 4), (9, true, 8), (10, true, 8), (12, true, 2), (13, true, 8), (14, true, 2), (15, true, 8), (16, true, 10), (18, true, 4), (19, true, 6), (20, true, 8), (21, true, 2), (22, true, 8), (23, true, 2), (24, true, 8), (25, true, 2), (26, true, 10), (28, true, 10), (30, true, 10), (33, true, 8), (34, true, 2), (35, true, 20), (37, true, 8), (38, true, 110), (39, true, 8), (40, true, 200), (41, true, 10), (42, true, 102), (44, true, 10), (46, true, 10), (47, true, 8), (48, true, 10), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 20), (54, true, 8), (55, true, 2), (56, true, 4), (57, true, 6), (58, true, 4), (59, true, 6), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 20), (64, true, 50), (66, true, 4), (67, true, 16), (68, true, 10), (70, true, 6), (71, true, 14), (72, true, 10), (73, true, 10), (75, true, 8), (76, true, 2), (77, true, 20), (79, true, 10), (80, true, 10), (81, true, 20), (82, true, 10), (83, true, 20), (84, true, 20), (85, true, 5), (86, true, 8), (87, true, 8), (88, true, 8), (90, false, 200), (91, true, 50), (92, true, 8), (93, false, 10), (94, false, 10), (95, false, 20), (96, false, 10), (97, true, 8), (100, true, 118), (101, false, 102)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse34_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse34)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (15, true, 2), (17, true, 2), (19, true, 2), (21, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (29, true, 2), (31, true, 2), (32, true, 2), (36, true, 4), (37, true, 2), (38, true, 2), (39, true, 22), (40, true, 40), (41, true, 2), (43, true, 2), (44, true, 2), (45, true, 20), (46, true, 2), (47, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 4), (54, true, 2), (57, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 4), (64, true, 12), (65, true, 2), (66, true, 2), (69, true, 2), (71, true, 4), (72, true, 2), (74, true, 2), (75, true, 2), (78, true, 4), (79, true, 2), (80, true, 2), (81, true, 4), (82, true, 2), (83, true, 4), (84, true, 4), (85, true, 1), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, false, 40), (91, true, 12), (92, true, 2), (93, false, 2), (94, false, 2), (95, false, 4), (96, false, 2), (97, true, 2), (100, true, 24), (101, true, 2), (102, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse34_subset r hr


end ProofLab.Erdos1011N41
