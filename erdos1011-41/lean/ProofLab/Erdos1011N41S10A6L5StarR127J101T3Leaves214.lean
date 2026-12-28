import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse214

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf428 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse214)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 6), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (18, true, 2), (19, true, 2), (21, true, 4), (24, true, 22), (25, true, 2), (26, true, 4), (27, true, 4), (28, true, 40), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 20), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 10), (38, true, 20), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 4), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 4), (52, true, 2), (53, true, 2), (54, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 4), (60, true, 2), (61, true, 2), (62, true, 2), (65, true, 4), (67, true, 2), (68, true, 2), (69, true, 4), (70, true, 2), (71, true, 4), (72, true, 4), (73, true, 1), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 22), (80, false, 4), (81, true, 32), (82, true, 2), (83, false, 40), (84, false, 4), (86, true, 2), (87, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse214_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf429 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse214)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 36), (6, true, 12), (7, true, 12), (9, true, 2), (10, true, 2), (11, true, 12), (12, true, 12), (13, true, 12), (15, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (22, true, 8), (23, true, 6), (24, true, 12), (25, true, 12), (26, true, 24), (27, true, 24), (28, true, 90), (29, true, 2), (30, true, 12), (31, true, 12), (33, true, 10), (34, true, 12), (35, true, 12), (36, true, 12), (37, true, 60), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 14), (44, true, 12), (45, true, 12), (46, true, 12), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 14), (52, true, 12), (53, true, 12), (55, true, 2), (56, true, 12), (57, true, 12), (58, true, 12), (59, true, 24), (60, true, 12), (61, true, 2), (63, true, 2), (64, true, 10), (66, true, 4), (67, true, 2), (68, true, 2), (69, true, 14), (70, true, 2), (71, true, 14), (72, true, 14), (73, true, 1), (74, true, 5), (75, true, 12), (76, true, 12), (77, true, 12), (78, true, 12), (79, true, 12), (80, false, 24), (81, true, 72), (82, true, 12), (83, false, 90), (84, false, 24), (86, true, 12), (87, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse214_subset r hr


end ProofLab.Erdos1011N41
