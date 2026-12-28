import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse161

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf322 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse161)
    (cert := [(0, true, 12), (3, true, 12), (4, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (10, true, 12), (13, true, 2), (14, true, 2), (15, true, 6), (18, true, 6), (19, true, 6), (22, true, 2), (24, true, 2), (26, true, 2), (28, true, 2), (30, true, 8), (31, true, 6), (32, true, 78), (33, true, 12), (34, true, 6), (39, true, 2), (41, true, 12), (42, true, 6), (44, true, 6), (45, true, 6), (46, true, 12), (47, true, 90), (48, true, 12), (49, true, 2), (50, true, 10), (51, true, 12), (52, true, 2), (54, true, 2), (55, true, 2), (56, true, 14), (57, true, 12), (58, true, 12), (59, true, 12), (60, true, 12), (61, true, 6), (63, true, 6), (65, true, 2), (66, true, 2), (68, true, 2), (69, true, 2), (70, true, 14), (72, true, 12), (73, true, 6), (74, true, 2), (75, true, 6), (76, true, 6), (77, true, 6), (79, true, 6), (80, true, 12), (82, true, 2), (83, true, 2), (84, true, 14), (86, true, 2), (87, true, 2), (88, true, 14), (89, true, 2), (92, true, 8), (93, true, 6), (94, true, 14), (95, true, 1), (96, true, 5), (97, true, 12), (98, true, 12), (99, true, 90), (101, true, 12), (103, false, 78), (105, true, 18), (109, true, 114), (111, true, 12), (112, true, 22), (113, true, 6), (114, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse161_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf323 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse161)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (5, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (16, true, 1), (17, true, 1), (20, true, 1), (21, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (29, true, 4), (32, true, 38), (34, true, 2), (35, true, 2), (36, true, 22), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 20), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 2), (47, true, 40), (48, true, 22), (49, true, 2), (52, true, 2), (53, true, 2), (55, true, 2), (56, true, 4), (60, true, 1), (62, true, 1), (64, true, 1), (65, true, 2), (66, true, 2), (67, true, 2), (69, true, 2), (70, true, 4), (71, true, 2), (72, true, 1), (74, true, 2), (76, true, 2), (77, true, 1), (78, true, 1), (79, true, 2), (81, true, 2), (83, true, 2), (84, true, 4), (85, true, 2), (87, true, 2), (88, true, 4), (90, true, 2), (91, true, 4), (94, true, 4), (95, true, 1), (97, true, 2), (99, true, 40), (100, true, 2), (101, true, 2), (102, true, 2), (103, false, 38), (105, true, 2), (106, true, 24), (108, true, 2), (109, true, 64), (110, true, 2), (111, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse161_subset r hr


end ProofLab.Erdos1011N41
