import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse259

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf518 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse259)
    (cert := [(0, true, 22), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 1), (14, true, 1), (15, true, 1), (18, true, 2), (19, true, 2), (22, true, 2), (24, true, 2), (26, true, 4), (27, true, 22), (28, true, 62), (29, true, 20), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 42), (36, true, 1), (38, true, 1), (39, true, 1), (40, true, 40), (43, true, 2), (44, true, 2), (47, true, 2), (49, true, 2), (51, true, 4), (52, true, 1), (53, true, 1), (55, true, 1), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 4), (62, true, 1), (63, true, 2), (64, true, 2), (66, true, 1), (69, true, 2), (71, true, 1), (72, true, 2), (74, true, 2), (76, true, 2), (78, true, 4), (79, true, 2), (80, true, 2), (81, true, 4), (83, true, 2), (86, true, 4), (88, true, 4), (89, true, 1), (90, true, 22), (91, true, 22), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 84), (96, true, 4), (97, false, 20), (98, true, 2), (99, true, 2), (100, true, 42), (101, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse259_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf519 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse259)
    (cert := [(0, true, 22), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (12, true, 1), (13, true, 1), (16, true, 1), (17, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (25, true, 4), (27, true, 60), (28, true, 22), (29, true, 20), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 40), (36, true, 1), (37, true, 38), (38, true, 1), (39, true, 1), (41, true, 2), (42, true, 2), (45, true, 2), (46, true, 2), (48, true, 2), (50, true, 4), (52, true, 1), (54, true, 1), (56, true, 1), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 4), (62, true, 2), (63, true, 1), (65, true, 2), (67, true, 2), (68, true, 1), (70, true, 1), (71, true, 2), (73, true, 2), (75, true, 2), (77, true, 4), (79, true, 2), (80, true, 2), (82, true, 4), (84, true, 2), (85, true, 4), (87, true, 4), (89, true, 1), (90, true, 22), (91, true, 22), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 82), (96, true, 4), (97, false, 20), (98, true, 2), (99, true, 2), (100, true, 40), (101, true, 2), (103, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse259_subset r hr


end ProofLab.Erdos1011N41
