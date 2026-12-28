import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse206

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf412 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse206)
    (cert := [(0, true, 112), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (8, true, 14), (9, true, 14), (10, true, 70), (11, true, 14), (12, true, 2), (14, true, 2), (15, true, 14), (16, true, 14), (18, true, 14), (19, true, 2), (21, true, 2), (23, true, 2), (25, true, 2), (26, true, 4), (27, true, 12), (29, true, 112), (30, true, 112), (31, true, 98), (32, true, 126), (33, true, 56), (34, true, 56), (35, true, 2), (37, true, 14), (41, true, 14), (42, true, 14), (43, true, 14), (44, true, 14), (46, true, 14), (47, true, 2), (49, true, 2), (51, true, 2), (52, true, 2), (53, true, 16), (55, true, 14), (57, true, 14), (58, true, 14), (59, true, 2), (60, true, 2), (61, true, 2), (63, true, 2), (64, true, 16), (67, true, 14), (68, true, 14), (69, true, 2), (71, true, 28), (72, true, 14), (73, true, 28), (76, true, 14), (77, true, 2), (78, true, 2), (79, true, 16), (81, true, 2), (83, true, 2), (84, true, 16), (86, true, 2), (87, true, 2), (88, true, 14), (89, true, 10), (90, true, 6), (91, true, 1), (92, true, 6), (93, true, 112), (94, true, 98), (95, true, 14), (96, true, 14), (97, true, 14), (98, true, 224), (100, true, 14), (101, false, 98), (102, true, 42), (103, false, 14), (105, true, 126), (106, false, 56), (107, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse206_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf413 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse206)
    (cert := [(0, true, 24), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 10), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (28, true, 4), (29, true, 72), (30, true, 24), (31, true, 22), (32, true, 2), (35, true, 2), (36, true, 2), (38, true, 48), (39, true, 8), (40, true, 2), (45, true, 54), (46, true, 2), (48, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (54, true, 4), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (64, true, 4), (65, true, 2), (66, true, 2), (70, true, 2), (71, true, 4), (72, true, 2), (74, true, 4), (75, true, 2), (77, true, 2), (78, true, 2), (80, true, 4), (81, true, 2), (82, true, 2), (85, true, 4), (86, true, 2), (88, true, 4), (89, true, 4), (91, true, 1), (93, true, 22), (94, true, 24), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 96), (100, true, 2), (101, false, 22), (102, true, 54), (103, false, 10), (105, true, 2), (108, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse206_subset r hr


end ProofLab.Erdos1011N41
