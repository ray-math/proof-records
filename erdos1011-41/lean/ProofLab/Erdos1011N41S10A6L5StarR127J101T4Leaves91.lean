import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse91

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf182 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse91)
    (cert := [(0, true, 144), (2, true, 22), (3, true, 22), (4, true, 22), (6, true, 22), (8, true, 22), (11, true, 22), (12, true, 18), (13, true, 4), (15, true, 4), (16, true, 11), (18, true, 11), (19, true, 11), (20, true, 4), (22, true, 4), (24, true, 4), (26, true, 4), (27, true, 10), (28, true, 14), (30, true, 2), (31, true, 144), (32, true, 144), (33, true, 122), (34, true, 22), (35, true, 22), (36, true, 22), (39, true, 22), (40, true, 4), (41, true, 11), (43, true, 22), (44, true, 22), (45, true, 11), (46, true, 11), (48, true, 22), (51, true, 4), (53, true, 4), (55, true, 4), (57, true, 4), (58, true, 26), (60, true, 11), (61, true, 11), (63, true, 11), (65, true, 4), (66, true, 4), (67, true, 4), (68, true, 4), (69, true, 26), (70, true, 22), (71, true, 11), (72, true, 4), (74, true, 11), (76, true, 22), (79, true, 11), (80, true, 22), (81, true, 4), (83, true, 4), (84, true, 26), (86, true, 4), (88, true, 4), (89, true, 26), (91, true, 4), (94, true, 6), (95, true, 20), (96, true, 2), (97, true, 9), (98, true, 144), (99, true, 22), (100, true, 144), (102, true, 22), (103, false, 26), (104, true, 288), (105, false, 122), (106, true, 22), (107, true, 44), (111, true, 22), (113, true, 22), (114, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse91_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf183 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse91)
    (cert := [(0, true, 18), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 1), (7, true, 2), (8, true, 2), (9, true, 1), (10, true, 2), (12, true, 2), (14, true, 2), (15, true, 2), (17, true, 1), (18, true, 1), (19, true, 1), (21, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (29, true, 4), (31, true, 58), (33, true, 16), (35, true, 2), (37, true, 2), (38, true, 2), (40, true, 2), (41, true, 1), (42, true, 40), (45, true, 1), (47, true, 1), (48, true, 2), (49, true, 18), (50, true, 42), (52, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (59, true, 4), (60, true, 1), (62, true, 1), (64, true, 1), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 4), (70, true, 2), (71, true, 1), (73, true, 2), (75, true, 1), (76, true, 1), (77, true, 1), (78, true, 1), (79, true, 2), (81, true, 2), (82, true, 2), (85, true, 4), (86, true, 2), (87, true, 2), (90, true, 4), (92, true, 2), (93, true, 4), (96, true, 1), (98, true, 16), (99, true, 2), (100, true, 18), (101, true, 2), (102, true, 2), (103, false, 4), (104, true, 58), (105, false, 16), (106, true, 62), (107, true, 2), (112, true, 4), (113, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse91_subset r hr


end ProofLab.Erdos1011N41
