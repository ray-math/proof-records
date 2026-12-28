import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse207

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf414 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse207)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (5, true, 22), (7, true, 22), (8, true, 22), (9, true, 110), (10, true, 22), (12, true, 18), (13, true, 18), (14, true, 22), (17, true, 22), (19, true, 22), (21, true, 12), (22, true, 6), (23, true, 18), (24, true, 10), (25, true, 4), (26, true, 4), (27, true, 18), (28, true, 40), (30, true, 22), (31, true, 22), (32, true, 110), (33, true, 380), (34, true, 88), (35, true, 88), (37, true, 18), (39, true, 22), (40, true, 132), (41, true, 22), (42, true, 22), (44, true, 18), (45, true, 18), (46, true, 18), (47, true, 40), (49, true, 22), (51, true, 22), (54, true, 22), (55, true, 18), (56, true, 18), (57, true, 18), (58, true, 22), (59, true, 154), (60, true, 22), (62, true, 22), (63, true, 578), (64, true, 22), (66, true, 40), (67, true, 44), (68, true, 18), (69, true, 44), (70, true, 22), (71, true, 44), (73, true, 22), (75, true, 18), (76, true, 18), (77, true, 40), (79, true, 18), (80, true, 18), (81, true, 40), (83, true, 18), (84, true, 40), (87, true, 18), (88, true, 22), (90, true, 9), (91, true, 2), (92, true, 22), (93, true, 380), (94, true, 22), (95, true, 22), (96, true, 22), (98, false, 380), (100, true, 22), (101, false, 18), (102, true, 802), (104, true, 132), (105, false, 132), (106, false, 88), (107, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse207_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf415 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse207)
    (cert := [(0, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (11, true, 2), (14, true, 4), (15, true, 2), (16, true, 4), (17, true, 2), (18, true, 4), (20, true, 2), (28, true, 2), (29, true, 4), (31, true, 4), (32, true, 2), (33, true, 2), (36, true, 2), (38, true, 90), (39, true, 6), (41, true, 6), (43, true, 6), (48, true, 6), (49, true, 2), (50, true, 4), (51, true, 4), (52, true, 2), (53, true, 4), (54, true, 2), (58, true, 4), (59, true, 4), (60, true, 4), (61, true, 4), (62, true, 4), (63, true, 6), (64, true, 4), (65, true, 4), (66, true, 2), (67, true, 12), (69, true, 12), (70, true, 6), (72, true, 12), (74, true, 6), (78, true, 6), (82, true, 6), (85, true, 4), (86, true, 2), (87, true, 2), (89, true, 4), (91, true, 3), (92, true, 4), (93, true, 6), (94, true, 4), (96, true, 4), (98, false, 2), (102, true, 30), (104, true, 6), (107, true, 2), (108, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse207_subset r hr


end ProofLab.Erdos1011N41
