import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse176

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf352 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse176)
    (cert := [(0, true, 5), (2, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 1), (9, true, 3), (10, true, 5), (11, true, 30), (12, true, 1), (13, true, 5), (14, true, 5), (17, true, 1), (18, true, 5), (19, true, 4), (20, true, 2), (22, true, 5), (24, true, 1), (27, true, 6), (29, true, 5), (30, true, 5), (31, true, 31), (32, true, 35), (33, true, 60), (34, true, 25), (35, true, 30), (38, true, 4), (39, true, 2), (41, true, 6), (43, true, 6), (44, true, 26), (45, true, 6), (49, true, 3), (50, true, 3), (52, true, 6), (53, true, 4), (55, true, 2), (56, true, 4), (57, true, 2), (58, true, 12), (59, true, 12), (61, true, 6), (63, true, 12), (65, true, 1), (66, true, 4), (67, true, 1), (69, true, 4), (70, true, 2), (72, true, 5), (73, true, 1), (75, true, 6), (78, true, 6), (80, true, 3), (81, true, 5), (82, true, 5), (83, true, 5), (84, true, 5), (88, false, 26), (89, true, 41), (90, true, 35), (91, true, 60), (92, false, 25), (93, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse176_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf353 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse176)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (7, true, 12), (10, true, 12), (11, true, 12), (12, true, 10), (15, true, 12), (16, true, 12), (17, true, 12), (18, true, 10), (19, true, 12), (20, true, 2), (21, true, 8), (22, true, 12), (23, true, 6), (24, true, 4), (25, true, 8), (26, true, 2), (27, true, 12), (28, true, 12), (29, true, 12), (31, true, 12), (36, true, 12), (37, true, 324), (40, true, 22), (42, true, 22), (43, true, 22), (46, true, 12), (47, true, 10), (48, true, 2), (49, true, 12), (50, true, 8), (51, true, 10), (52, true, 12), (53, true, 6), (54, true, 12), (55, true, 4), (56, true, 12), (57, true, 10), (58, true, 44), (60, true, 44), (62, true, 22), (63, true, 44), (64, true, 12), (67, true, 10), (68, true, 4), (71, true, 18), (74, true, 22), (76, true, 22), (77, true, 12), (79, true, 10), (80, true, 11), (82, true, 12), (83, true, 12), (84, true, 12), (85, true, 12), (86, true, 12), (89, true, 24), (93, true, 12), (94, false, 324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse176_subset r hr


end ProofLab.Erdos1011N41
