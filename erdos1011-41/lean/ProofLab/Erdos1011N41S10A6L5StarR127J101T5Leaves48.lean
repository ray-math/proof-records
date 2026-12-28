import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse48

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf96 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse48)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (5, true, 8), (7, true, 64), (8, true, 8), (9, true, 10), (10, true, 8), (11, true, 6), (12, true, 8), (13, true, 6), (14, true, 4), (15, true, 8), (16, true, 8), (17, true, 2), (18, true, 8), (19, true, 8), (20, true, 2), (21, true, 18), (22, true, 46), (23, true, 8), (24, true, 172), (25, true, 56), (26, true, 56), (28, true, 8), (31, true, 38), (33, true, 18), (34, true, 18), (36, true, 18), (37, true, 52), (38, true, 18), (39, true, 2), (40, true, 8), (41, true, 8), (42, true, 18), (44, true, 18), (46, true, 8), (47, true, 8), (48, true, 2), (50, true, 36), (51, true, 28), (52, true, 8), (54, true, 18), (55, true, 36), (57, true, 8), (58, true, 10), (60, true, 18), (61, true, 10), (62, true, 8), (63, true, 18), (66, true, 16), (67, true, 2), (68, true, 9), (70, true, 8), (71, true, 8), (72, true, 8), (73, true, 8), (75, false, 56), (76, true, 226), (77, true, 8), (78, false, 38), (79, false, 52), (80, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse48_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf97 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse48)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (4, true, 5), (5, true, 5), (6, true, 4), (7, true, 5), (8, true, 30), (9, true, 1), (10, true, 5), (11, true, 5), (13, true, 5), (14, true, 1), (15, true, 5), (16, true, 1), (19, true, 3), (20, true, 3), (21, true, 6), (22, true, 12), (23, true, 5), (24, true, 24), (27, true, 35), (28, true, 60), (29, true, 25), (30, true, 30), (31, true, 7), (32, true, 5), (33, true, 1), (34, true, 6), (35, true, 5), (36, true, 1), (37, true, 19), (38, true, 6), (40, true, 5), (41, true, 1), (42, true, 6), (43, true, 2), (45, true, 4), (46, true, 5), (47, true, 1), (49, true, 1), (50, true, 11), (51, true, 12), (53, true, 6), (56, true, 12), (59, true, 6), (60, true, 6), (61, true, 6), (64, true, 6), (65, true, 5), (66, true, 1), (68, true, 3), (69, true, 5), (70, true, 5), (71, true, 5), (72, true, 5), (73, true, 5), (76, true, 41), (77, true, 60), (78, false, 7), (79, false, 19), (80, true, 35), (81, false, 25), (82, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse48_subset r hr


end ProofLab.Erdos1011N41
