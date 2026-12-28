import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse96

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf192 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse96)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 4), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 4), (19, true, 1), (20, true, 2), (21, true, 1), (22, true, 1), (23, true, 2), (24, true, 2), (25, true, 4), (26, true, 2), (27, true, 2), (28, true, 4), (29, true, 2), (30, true, 4), (31, true, 4), (32, true, 2), (33, true, 30), (35, true, 2), (37, true, 2), (39, true, 2), (40, true, 2), (42, true, 4), (45, true, 1), (47, true, 2), (48, true, 1), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 4), (54, true, 2), (55, true, 2), (58, true, 4), (60, true, 2), (61, true, 4), (62, true, 4), (63, true, 1), (65, true, 2), (66, true, 1), (67, true, 2), (69, true, 2), (70, true, 2), (74, true, 4), (76, true, 2), (77, true, 2), (78, true, 4), (79, true, 2), (80, true, 4), (81, true, 4), (83, true, 2), (84, true, 1), (85, true, 2), (87, true, 2), (91, true, 4), (92, true, 1), (93, true, 1), (94, true, 1), (95, true, 1), (96, true, 2), (97, true, 2), (98, true, 4), (99, true, 4), (100, true, 2), (101, true, 4), (102, true, 4), (103, true, 4), (104, true, 1), (107, true, 2), (109, true, 2), (110, true, 2), (111, true, 2), (112, true, 2), (113, false, 54), (114, true, 2), (115, false, 52), (116, true, 2), (122, true, 1), (123, true, 1), (124, true, 2), (125, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse96_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf193 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse96)
    (cert := [(0, true, 38), (1, true, 38), (2, true, 38), (3, true, 38), (4, true, 38), (5, true, 38), (6, true, 38), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 44), (13, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 44), (19, true, 19), (20, true, 6), (21, true, 19), (22, true, 19), (23, true, 6), (24, true, 6), (25, true, 44), (26, true, 6), (27, true, 6), (28, true, 44), (29, true, 6), (30, true, 44), (31, true, 44), (32, true, 38), (34, true, 38), (36, true, 6), (38, true, 6), (39, true, 6), (41, true, 6), (43, true, 18), (44, true, 26), (45, true, 19), (46, true, 6), (48, true, 19), (49, true, 38), (50, true, 6), (51, true, 6), (52, true, 44), (53, true, 6), (56, true, 6), (57, true, 12), (59, true, 32), (60, true, 6), (61, true, 44), (62, true, 44), (63, true, 19), (64, true, 6), (66, true, 19), (67, true, 38), (68, true, 6), (71, true, 6), (72, true, 10), (73, true, 32), (75, true, 2), (76, true, 6), (77, true, 6), (78, true, 44), (79, true, 6), (80, true, 44), (81, true, 44), (82, true, 6), (84, true, 19), (85, true, 38), (86, true, 6), (88, true, 2), (89, true, 16), (90, true, 26), (92, true, 19), (93, true, 19), (94, true, 19), (95, true, 19), (96, true, 38), (97, true, 6), (98, true, 44), (99, true, 44), (100, true, 6), (101, true, 44), (102, true, 44), (103, true, 44), (105, true, 6), (106, true, 13), (107, true, 38), (108, true, 32), (109, true, 38), (110, true, 38), (111, true, 38), (112, true, 38), (113, false, 450), (114, true, 38), (115, false, 412), (116, true, 38), (122, true, 19), (123, true, 19), (124, true, 38), (125, true, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse96_subset r hr


end ProofLab.Erdos1011N41
