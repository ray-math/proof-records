import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse50

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf100 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 10), (10, true, 12), (11, true, 12), (14, true, 12), (15, true, 6), (16, true, 4), (17, true, 12), (18, true, 10), (19, true, 12), (20, true, 2), (21, true, 8), (26, true, 2), (27, true, 12), (28, true, 8), (29, true, 12), (30, true, 12), (31, true, 12), (33, true, 12), (34, true, 12), (37, true, 336), (41, true, 22), (43, true, 22), (45, true, 22), (51, true, 12), (53, true, 10), (54, true, 6), (55, true, 12), (56, true, 4), (57, true, 2), (58, true, 12), (59, true, 8), (60, true, 10), (61, true, 12), (66, true, 10), (67, true, 12), (70, true, 44), (74, true, 44), (76, true, 22), (79, true, 44), (80, true, 22), (84, true, 22), (89, true, 22), (91, true, 4), (92, true, 18), (94, true, 12), (95, true, 10), (96, true, 11), (99, true, 12), (100, true, 12), (101, true, 12), (102, true, 12), (105, true, 36), (106, true, 12), (110, true, 12), (113, false, 336)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf101 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (8, true, 12), (9, true, 12), (12, true, 2), (13, true, 2), (14, true, 6), (18, true, 6), (19, true, 6), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (28, true, 14), (29, true, 16), (30, true, 12), (31, true, 98), (32, true, 12), (33, true, 10), (34, true, 12), (35, true, 12), (36, true, 2), (38, true, 102), (39, true, 4), (40, true, 6), (42, true, 6), (44, true, 6), (46, true, 86), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (52, true, 14), (55, true, 6), (59, true, 6), (60, true, 6), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 8), (67, true, 6), (68, true, 12), (69, true, 6), (71, true, 2), (72, true, 6), (73, true, 6), (75, true, 6), (77, true, 6), (78, true, 12), (81, true, 2), (82, true, 2), (83, true, 14), (85, true, 2), (86, true, 2), (87, true, 6), (88, true, 8), (90, true, 2), (91, true, 14), (93, true, 14), (97, true, 1), (98, true, 5), (99, true, 12), (100, true, 12), (101, true, 12), (102, true, 12), (105, true, 126), (106, true, 10), (107, false, 4), (108, false, 86), (109, true, 12), (110, true, 24), (113, true, 102)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_subset r hr


end ProofLab.Erdos1011N41
