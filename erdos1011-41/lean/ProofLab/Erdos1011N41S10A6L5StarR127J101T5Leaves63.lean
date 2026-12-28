import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse63

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf126 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse63)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (5, true, 6), (6, true, 6), (8, true, 6), (10, true, 6), (11, true, 1), (12, true, 1), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 7), (22, true, 51), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 5), (28, true, 1), (29, true, 45), (32, true, 3), (34, true, 3), (35, true, 3), (36, true, 6), (37, true, 51), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 7), (44, true, 3), (45, true, 3), (46, true, 3), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 6), (52, true, 1), (54, true, 6), (55, true, 3), (56, true, 1), (57, true, 3), (59, true, 6), (60, true, 3), (61, true, 3), (62, true, 3), (63, true, 1), (64, true, 1), (65, true, 7), (67, true, 1), (68, true, 1), (69, true, 7), (71, true, 1), (72, true, 7), (74, true, 5), (75, true, 2), (76, true, 1), (77, true, 2), (78, true, 6), (79, true, 6), (80, true, 6), (81, true, 6), (82, true, 6), (84, true, 12), (85, true, 63), (86, true, 5), (88, false, 45), (89, true, 57)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse63_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf127 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse63)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 1), (5, true, 2), (6, true, 2), (7, true, 1), (8, true, 2), (9, true, 2), (10, true, 2), (13, true, 1), (14, true, 1), (15, true, 1), (21, true, 2), (22, true, 2), (23, true, 12), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (30, true, 2), (31, true, 12), (32, true, 1), (33, true, 10), (34, true, 1), (35, true, 1), (43, true, 2), (44, true, 1), (45, true, 1), (46, true, 1), (52, true, 2), (53, true, 1), (54, true, 2), (58, true, 1), (59, true, 2), (60, true, 1), (61, true, 1), (62, true, 1), (66, true, 2), (70, true, 2), (73, true, 2), (74, true, 2), (77, true, 1), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (84, true, 4), (85, true, 16), (86, true, 2), (88, true, 14), (89, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse63_subset r hr


end ProofLab.Erdos1011N41
