import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse84

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf168 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse84)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (8, true, 14), (10, true, 14), (14, true, 14), (15, true, 14), (16, true, 14), (17, true, 4), (20, true, 4), (22, true, 7), (24, true, 7), (27, true, 7), (30, true, 4), (33, true, 4), (34, true, 2), (35, true, 2), (37, true, 4), (38, true, 10), (39, true, 8), (42, true, 8), (43, true, 20), (45, true, 14), (46, true, 196), (47, true, 154), (50, true, 4), (52, true, 7), (54, true, 7), (56, true, 7), (59, true, 4), (60, true, 4), (62, true, 4), (64, true, 4), (66, true, 18), (69, true, 7), (70, true, 7), (73, true, 7), (76, true, 4), (78, true, 4), (80, true, 4), (82, true, 4), (84, true, 18), (85, true, 7), (86, true, 7), (87, true, 7), (88, true, 4), (89, true, 7), (90, true, 7), (91, true, 7), (93, true, 14), (94, true, 7), (97, true, 4), (99, true, 4), (101, true, 18), (102, true, 4), (103, true, 4), (104, true, 18), (106, true, 4), (108, true, 18), (110, true, 18), (113, true, 4), (114, true, 3), (115, true, 14), (116, true, 8), (117, true, 14), (118, true, 34), (119, true, 168), (125, false, 8), (127, false, 20), (128, true, 210), (129, false, 154), (130, true, 14), (131, true, 14), (132, true, 14), (133, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse84_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf169 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse84)
    (cert := [(0, true, 16), (1, true, 16), (4, true, 16), (5, true, 16), (7, true, 16), (8, true, 16), (9, true, 160), (11, true, 16), (12, true, 16), (13, true, 16), (17, true, 30), (18, true, 16), (19, true, 14), (21, true, 16), (23, true, 16), (24, true, 16), (25, true, 16), (26, true, 16), (27, true, 16), (28, true, 4), (29, true, 26), (31, true, 12), (32, true, 16), (33, true, 2), (34, true, 30), (36, true, 30), (39, true, 62), (40, true, 144), (41, true, 144), (42, true, 196), (43, true, 564), (44, true, 16), (45, true, 144), (48, true, 512), (49, true, 776), (51, true, 30), (53, true, 32), (55, true, 32), (56, true, 32), (57, true, 208), (58, true, 30), (60, true, 30), (61, true, 30), (63, true, 30), (65, true, 62), (67, true, 16), (68, true, 16), (71, true, 16), (72, true, 16), (74, true, 32), (75, true, 30), (77, true, 30), (79, true, 30), (81, true, 30), (83, true, 62), (87, true, 64), (88, true, 30), (90, true, 64), (92, true, 32), (94, true, 64), (95, true, 32), (96, true, 30), (98, true, 30), (100, true, 62), (102, true, 30), (103, true, 30), (104, true, 62), (105, true, 30), (107, true, 62), (109, true, 62), (111, true, 15), (112, true, 1), (116, true, 212), (117, true, 16), (118, true, 580), (119, true, 16), (122, false, 144), (123, false, 144), (125, false, 196), (127, false, 564), (128, true, 160), (129, true, 1288), (130, false, 208)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse84_subset r hr


end ProofLab.Erdos1011N41
