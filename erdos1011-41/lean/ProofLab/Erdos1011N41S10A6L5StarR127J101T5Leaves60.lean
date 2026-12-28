import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse60

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf120 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse60)
    (cert := [(0, true, 14), (4, true, 14), (5, true, 14), (6, true, 6), (7, true, 14), (9, true, 8), (10, true, 14), (11, true, 14), (12, true, 14), (13, true, 14), (16, true, 5), (17, true, 6), (20, true, 11), (21, true, 11), (26, true, 14), (27, true, 56), (28, true, 14), (29, true, 14), (31, true, 14), (32, true, 14), (33, true, 14), (34, true, 14), (36, true, 42), (37, true, 9), (39, true, 2), (40, true, 11), (41, true, 3), (43, true, 8), (50, true, 14), (51, true, 8), (53, true, 3), (55, true, 11), (56, true, 11), (62, true, 14), (65, true, 25), (67, true, 3), (68, true, 9), (69, true, 13), (71, true, 5), (72, true, 3), (74, true, 3), (75, true, 14), (76, true, 8), (77, true, 8), (81, true, 14), (84, true, 14), (86, true, 14), (87, true, 14), (89, true, 4), (91, true, 3), (92, true, 14), (93, true, 14), (94, true, 14), (96, true, 14), (99, true, 14), (100, true, 84), (101, true, 14), (103, false, 42), (105, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse60_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf121 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse60)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (8, true, 6), (9, true, 6), (11, true, 6), (13, true, 6), (14, true, 1), (15, true, 1), (18, true, 3), (19, true, 3), (21, true, 3), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 7), (27, true, 51), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 6), (34, true, 5), (35, true, 1), (36, true, 45), (38, true, 3), (40, true, 3), (42, true, 3), (44, true, 6), (45, true, 51), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 7), (52, true, 3), (54, true, 3), (56, true, 3), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 6), (62, true, 1), (63, true, 6), (64, true, 3), (66, true, 1), (67, true, 3), (70, true, 6), (73, true, 3), (74, true, 3), (75, true, 3), (78, true, 1), (79, true, 1), (80, true, 7), (82, true, 1), (83, true, 1), (84, true, 7), (85, true, 1), (86, true, 7), (87, true, 5), (88, true, 2), (90, true, 1), (91, true, 2), (92, true, 6), (94, true, 6), (95, true, 6), (96, true, 6), (97, true, 6), (99, true, 12), (100, true, 63), (101, true, 5), (103, false, 45), (104, true, 57)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse60_subset r hr


end ProofLab.Erdos1011N41
