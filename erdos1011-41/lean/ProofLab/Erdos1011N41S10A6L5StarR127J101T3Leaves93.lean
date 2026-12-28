import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse93

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf186 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse93)
    (cert := [(0, true, 14), (1, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (8, true, 14), (11, true, 8), (12, true, 14), (13, true, 6), (16, true, 6), (17, true, 7), (21, true, 7), (23, true, 7), (26, true, 2), (27, true, 4), (28, true, 6), (30, true, 6), (33, true, 6), (35, true, 14), (36, true, 2), (37, true, 4), (38, true, 148), (39, true, 50), (43, true, 162), (44, true, 64), (46, true, 14), (47, true, 14), (50, true, 6), (52, true, 7), (54, true, 14), (55, true, 14), (56, true, 7), (58, true, 7), (59, true, 6), (60, true, 6), (62, true, 6), (63, true, 6), (64, true, 20), (66, true, 7), (68, true, 14), (69, true, 14), (70, true, 7), (72, true, 7), (73, true, 6), (74, true, 6), (76, true, 6), (77, true, 6), (78, true, 20), (80, true, 14), (81, true, 7), (83, true, 6), (85, true, 7), (86, true, 14), (89, true, 7), (90, true, 14), (94, true, 6), (96, true, 6), (97, true, 20), (99, true, 6), (101, true, 6), (102, true, 20), (104, true, 6), (105, true, 20), (107, true, 20), (109, true, 3), (110, true, 4), (111, true, 64), (112, true, 162), (113, true, 14), (114, true, 14), (115, false, 148), (120, false, 50), (122, true, 226), (123, true, 28), (124, true, 28), (125, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse93_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf187 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse93)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (6, true, 20), (7, true, 180), (8, true, 20), (9, true, 230), (10, true, 30), (11, true, 20), (12, true, 20), (13, true, 50), (14, true, 20), (15, true, 10), (16, true, 20), (17, true, 24), (18, true, 22), (19, true, 4), (20, true, 20), (21, true, 20), (22, true, 10), (23, true, 20), (24, true, 20), (25, true, 10), (26, true, 50), (28, true, 50), (29, true, 50), (31, true, 20), (32, true, 10), (33, true, 20), (34, true, 100), (40, true, 350), (41, true, 1920), (42, true, 510), (45, true, 210), (48, true, 210), (49, true, 970), (50, true, 50), (51, true, 330), (53, true, 50), (57, true, 50), (58, true, 50), (59, true, 50), (61, true, 50), (62, true, 50), (63, true, 50), (64, true, 100), (65, true, 2), (66, true, 24), (67, true, 24), (71, true, 50), (72, true, 50), (73, true, 50), (75, true, 50), (76, true, 50), (77, true, 50), (78, true, 100), (79, true, 4), (82, true, 104), (84, true, 50), (87, true, 100), (88, true, 50), (91, true, 100), (92, true, 20), (93, true, 30), (94, true, 50), (95, true, 50), (97, true, 100), (98, true, 50), (100, true, 50), (103, true, 100), (104, true, 50), (106, true, 100), (107, true, 100), (108, true, 25), (112, true, 20), (113, true, 530), (114, true, 990), (120, true, 2270), (121, false, 510), (122, false, 210), (123, false, 970), (124, false, 210), (125, false, 330)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse93_subset r hr


end ProofLab.Erdos1011N41
