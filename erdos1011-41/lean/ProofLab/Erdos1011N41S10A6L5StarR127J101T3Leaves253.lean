import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse253

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf506 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse253)
    (cert := [(0, true, 22), (1, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (19, true, 1), (20, true, 1), (23, true, 1), (24, true, 2), (27, true, 2), (28, true, 2), (30, true, 2), (32, true, 4), (34, true, 62), (35, true, 22), (36, true, 20), (37, true, 2), (38, true, 2), (41, true, 2), (42, true, 2), (44, true, 1), (45, true, 40), (49, true, 1), (51, true, 1), (53, true, 2), (54, true, 42), (55, true, 2), (58, true, 2), (59, true, 2), (61, true, 2), (63, true, 4), (65, true, 1), (67, true, 1), (69, true, 1), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (75, true, 4), (76, true, 1), (78, true, 1), (79, true, 1), (81, true, 2), (83, true, 2), (84, true, 1), (85, true, 1), (86, true, 1), (87, true, 1), (88, true, 2), (90, true, 2), (92, true, 4), (94, true, 2), (95, true, 2), (99, true, 4), (101, true, 2), (102, true, 4), (104, true, 4), (106, true, 1), (107, true, 22), (109, true, 22), (110, true, 2), (111, true, 2), (112, true, 2), (113, true, 84), (114, true, 4), (115, false, 20), (119, true, 2), (120, false, 40), (121, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse253_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf507 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse253)
    (cert := [(0, true, 44), (2, true, 4), (4, true, 4), (5, true, 4), (8, true, 4), (9, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 2), (16, true, 4), (17, true, 4), (18, true, 2), (21, true, 2), (22, true, 1), (23, true, 1), (25, true, 4), (26, true, 4), (29, true, 4), (31, true, 4), (33, true, 8), (35, true, 132), (36, true, 40), (37, true, 4), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 2), (46, true, 4), (47, true, 44), (48, true, 93), (49, true, 2), (50, true, 1), (52, true, 88), (56, true, 4), (57, true, 4), (60, true, 4), (62, true, 4), (64, true, 8), (65, true, 2), (66, true, 2), (68, true, 2), (70, true, 4), (71, true, 4), (72, true, 4), (73, true, 2), (74, true, 2), (75, true, 8), (76, true, 4), (77, true, 2), (80, true, 4), (82, true, 2), (84, true, 4), (86, true, 1), (87, true, 5), (89, true, 4), (91, true, 4), (93, true, 8), (94, true, 4), (96, true, 2), (97, true, 2), (98, true, 8), (100, true, 4), (103, true, 8), (105, true, 8), (106, true, 2), (107, true, 40), (108, true, 4), (109, true, 44), (110, true, 4), (111, true, 4), (113, true, 132), (114, true, 4), (115, false, 40), (119, true, 12), (120, true, 141), (121, false, 3), (124, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse253_subset r hr


end ProofLab.Erdos1011N41
