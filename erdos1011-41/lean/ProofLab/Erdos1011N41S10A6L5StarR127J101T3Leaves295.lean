import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse295

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf590 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse295)
    (cert := [(0, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 10), (13, true, 12), (14, true, 12), (17, true, 12), (18, true, 10), (19, true, 12), (20, true, 6), (21, true, 4), (22, true, 12), (23, true, 2), (24, true, 8), (29, true, 8), (30, true, 2), (31, true, 12), (32, true, 12), (33, true, 12), (34, true, 12), (35, true, 12), (37, true, 12), (39, true, 336), (43, true, 22), (45, true, 22), (47, true, 22), (54, true, 22), (56, true, 2), (57, true, 12), (58, true, 8), (59, true, 6), (60, true, 12), (61, true, 4), (62, true, 10), (63, true, 12), (68, true, 10), (69, true, 12), (71, true, 44), (76, true, 44), (77, true, 22), (80, true, 44), (81, true, 22), (85, true, 12), (86, true, 10), (89, true, 4), (90, true, 12), (91, true, 6), (94, true, 22), (96, true, 22), (97, true, 11), (99, true, 12), (100, true, 12), (101, true, 12), (103, true, 12), (105, true, 12), (106, true, 36), (107, true, 12), (111, false, 336)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse295_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf591 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse295)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 10), (12, true, 2), (15, true, 2), (16, true, 2), (18, true, 1), (19, true, 1), (23, true, 1), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 4), (32, true, 52), (33, true, 2), (34, true, 24), (35, true, 2), (36, true, 2), (38, true, 2), (40, true, 64), (41, true, 40), (42, true, 1), (44, true, 1), (46, true, 1), (48, true, 22), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 4), (55, true, 10), (56, true, 1), (59, true, 1), (63, true, 1), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 4), (70, true, 1), (72, true, 2), (73, true, 2), (74, true, 1), (75, true, 2), (78, true, 2), (79, true, 1), (82, true, 2), (83, true, 2), (84, true, 4), (87, true, 2), (88, true, 2), (89, true, 4), (92, true, 2), (93, true, 4), (95, true, 4), (98, true, 1), (99, true, 2), (101, true, 2), (102, true, 2), (103, true, 2), (105, true, 4), (106, true, 78), (109, false, 40), (110, false, 22), (111, true, 64), (113, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse295_subset r hr


end ProofLab.Erdos1011N41
