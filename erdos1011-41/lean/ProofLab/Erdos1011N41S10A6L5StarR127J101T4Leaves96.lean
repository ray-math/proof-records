import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse96

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf192 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse96)
    (cert := [(0, true, 39), (3, true, 39), (4, true, 39), (6, true, 39), (8, true, 39), (9, true, 273), (10, true, 39), (11, true, 39), (12, true, 39), (13, true, 39), (16, true, 6), (18, true, 6), (20, true, 65), (21, true, 13), (22, true, 65), (23, true, 13), (24, true, 39), (25, true, 39), (27, true, 6), (28, true, 6), (30, true, 6), (33, true, 6), (35, true, 9), (36, true, 27), (37, true, 27), (38, true, 21), (39, true, 39), (40, true, 39), (41, true, 546), (42, true, 234), (43, true, 273), (45, true, 435), (46, true, 6), (48, true, 65), (49, true, 13), (51, true, 78), (53, true, 78), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 6), (60, true, 84), (62, true, 52), (63, true, 26), (65, true, 78), (66, true, 78), (69, true, 6), (70, true, 6), (71, true, 6), (72, true, 6), (73, true, 84), (74, true, 52), (75, true, 65), (76, true, 39), (78, true, 6), (79, true, 52), (80, true, 104), (82, true, 26), (83, true, 65), (84, true, 39), (87, true, 156), (89, true, 6), (91, true, 6), (92, true, 33), (93, true, 39), (94, true, 12), (95, true, 6), (96, true, 6), (97, true, 84), (98, true, 6), (99, true, 84), (100, true, 3), (101, true, 36), (102, true, 39), (104, true, 39), (105, true, 39), (106, true, 39), (107, false, 84), (109, true, 624), (110, false, 435), (111, false, 234), (114, false, 78), (115, false, 273)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse96_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf193 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse96)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (5, true, 26), (7, true, 26), (8, true, 26), (9, true, 26), (10, true, 26), (12, true, 26), (13, true, 26), (14, true, 26), (15, true, 22), (17, true, 22), (19, true, 26), (22, true, 26), (25, true, 26), (26, true, 22), (28, true, 22), (29, true, 22), (31, true, 8), (32, true, 10), (33, true, 4), (34, true, 32), (37, true, 16), (39, true, 208), (40, true, 26), (41, true, 26), (44, true, 26), (45, true, 490), (46, true, 22), (47, true, 182), (50, true, 26), (52, true, 26), (54, true, 26), (55, true, 22), (57, true, 22), (58, true, 22), (59, true, 22), (60, true, 48), (61, true, 26), (64, true, 26), (67, true, 26), (68, true, 4), (69, true, 18), (70, true, 22), (71, true, 22), (72, true, 22), (73, true, 48), (75, true, 52), (77, true, 22), (80, true, 26), (81, true, 26), (85, true, 26), (86, true, 26), (88, true, 26), (89, true, 22), (90, true, 22), (92, true, 44), (94, true, 4), (95, true, 22), (96, true, 22), (97, true, 48), (98, true, 22), (99, true, 48), (100, true, 11), (101, true, 2), (102, true, 26), (103, true, 26), (105, true, 26), (106, true, 26), (107, false, 48), (109, true, 260), (110, false, 490), (114, false, 26), (115, true, 26), (116, false, 182)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse96_subset r hr


end ProofLab.Erdos1011N41
