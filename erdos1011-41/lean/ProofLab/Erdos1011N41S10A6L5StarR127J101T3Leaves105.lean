import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse105

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf210 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse105)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 2), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 6), (8, true, 4), (9, true, 4), (10, true, 10), (12, true, 4), (13, true, 2), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 2), (18, true, 4), (19, true, 4), (20, true, 2), (21, true, 4), (22, true, 6), (23, true, 10), (25, true, 10), (27, true, 10), (29, true, 4), (30, true, 2), (31, true, 4), (32, true, 20), (36, true, 70), (37, true, 266), (38, true, 188), (39, true, 4), (40, true, 4), (41, true, 74), (42, true, 10), (43, true, 66), (48, true, 10), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 10), (54, true, 10), (55, true, 20), (56, true, 2), (57, true, 8), (59, true, 10), (60, true, 14), (61, true, 10), (62, true, 10), (63, true, 10), (64, true, 10), (65, true, 20), (68, true, 20), (70, true, 10), (73, true, 20), (76, true, 10), (77, true, 2), (78, true, 18), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 20), (84, true, 10), (86, true, 10), (87, true, 20), (88, true, 10), (89, true, 20), (90, true, 20), (91, true, 5), (94, true, 4), (95, true, 4), (96, true, 192), (97, true, 78), (98, true, 4), (104, true, 336), (105, false, 188), (106, true, 8), (107, false, 10), (108, false, 74), (112, false, 24), (113, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse105_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf211 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse105)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (8, true, 8), (9, true, 8), (11, true, 4), (13, true, 4), (15, true, 2), (16, true, 4), (19, true, 6), (21, true, 6), (24, true, 4), (26, true, 4), (28, true, 4), (29, true, 4), (33, true, 4), (34, true, 4), (35, true, 4), (37, true, 136), (38, true, 88), (39, true, 8), (41, true, 40), (42, true, 4), (44, true, 8), (45, true, 8), (46, true, 4), (47, true, 6), (49, true, 2), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 12), (56, true, 6), (58, true, 6), (61, true, 4), (62, true, 4), (63, true, 4), (64, true, 4), (65, true, 12), (66, true, 2), (67, true, 8), (69, true, 4), (70, true, 4), (71, true, 8), (72, true, 2), (74, true, 4), (75, true, 4), (77, true, 6), (78, true, 8), (79, true, 2), (80, true, 2), (81, true, 4), (82, true, 4), (83, true, 12), (85, true, 4), (86, true, 4), (87, true, 12), (88, true, 4), (89, true, 12), (90, true, 12), (91, true, 1), (92, true, 1), (93, true, 2), (94, true, 8), (95, true, 8), (96, true, 96), (97, true, 48), (98, true, 8), (104, true, 136), (105, false, 88), (106, true, 8), (107, false, 6), (108, false, 40), (112, false, 6), (113, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse105_subset r hr


end ProofLab.Erdos1011N41
