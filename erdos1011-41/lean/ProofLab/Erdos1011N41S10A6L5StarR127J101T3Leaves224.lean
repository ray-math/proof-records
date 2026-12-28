import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse224

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf448 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(852, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(852, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse224)
    (cert := [(0, true, 14), (1, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (8, true, 14), (9, true, 14), (10, true, 6), (13, true, 6), (14, true, 14), (16, true, 14), (18, true, 14), (19, true, 6), (21, true, 6), (23, true, 6), (24, true, 6), (25, true, 20), (27, true, 142), (28, true, 56), (31, true, 42), (32, true, 56), (33, true, 6), (35, true, 134), (37, true, 14), (38, true, 42), (40, true, 14), (41, true, 14), (47, true, 56), (48, true, 56), (49, true, 6), (51, true, 42), (52, true, 14), (53, true, 14), (54, true, 190), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 20), (59, true, 14), (61, true, 14), (62, true, 14), (64, true, 6), (66, true, 6), (67, true, 4), (68, true, 2), (70, true, 6), (71, true, 4), (72, true, 14), (73, true, 2), (75, true, 14), (77, true, 14), (78, true, 6), (80, true, 14), (81, true, 14), (82, true, 14), (84, true, 28), (87, true, 14), (89, true, 6), (90, true, 6), (91, true, 20), (93, true, 6), (94, true, 6), (95, true, 20), (97, true, 6), (98, true, 20), (99, true, 20), (100, true, 3), (101, true, 4), (102, true, 14), (103, true, 14), (105, true, 14), (108, true, 112), (109, true, 198), (111, false, 134), (112, false, 42), (113, true, 218), (115, false, 42), (117, true, 98)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse224_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf449 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(852, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(852, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse224)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (6, true, 14), (7, true, 14), (8, true, 70), (9, true, 14), (11, true, 6), (12, true, 6), (15, true, 14), (17, true, 14), (18, true, 14), (20, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (26, true, 20), (27, true, 64), (28, true, 154), (29, true, 126), (30, true, 56), (34, true, 6), (35, true, 50), (36, true, 14), (38, true, 140), (39, true, 14), (42, true, 14), (43, true, 14), (44, true, 42), (45, true, 42), (46, true, 246), (47, true, 70), (50, true, 6), (51, true, 56), (52, true, 14), (53, true, 8), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 20), (60, true, 14), (61, true, 14), (63, true, 14), (64, true, 6), (65, true, 2), (66, true, 4), (67, true, 6), (69, true, 6), (71, true, 2), (73, true, 8), (74, true, 10), (75, true, 14), (76, true, 14), (78, true, 6), (79, true, 28), (83, true, 14), (85, true, 14), (86, true, 14), (88, true, 14), (89, true, 6), (90, true, 6), (92, true, 20), (93, true, 6), (94, true, 6), (96, true, 20), (97, true, 6), (98, true, 20), (99, true, 20), (100, true, 3), (101, true, 4), (103, true, 14), (104, true, 14), (105, true, 14), (107, false, 56), (108, true, 70), (109, true, 344), (111, false, 50), (112, false, 140), (113, true, 22), (115, false, 56), (116, true, 344)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse224_subset r hr


end ProofLab.Erdos1011N41
