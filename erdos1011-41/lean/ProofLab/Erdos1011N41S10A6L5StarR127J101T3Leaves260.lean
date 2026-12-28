import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse260

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf520 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse260)
    (cert := [(0, true, 22), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (14, true, 1), (16, true, 1), (18, true, 1), (19, true, 2), (22, true, 2), (23, true, 2), (26, true, 2), (31, true, 4), (33, true, 22), (34, true, 20), (35, true, 2), (36, true, 2), (38, true, 2), (39, true, 42), (40, true, 2), (41, true, 42), (43, true, 1), (44, true, 2), (45, true, 22), (46, true, 1), (47, true, 1), (48, true, 2), (50, true, 2), (51, true, 40), (55, true, 2), (57, true, 2), (59, true, 2), (61, true, 4), (62, true, 1), (65, true, 1), (67, true, 1), (69, true, 2), (70, true, 2), (71, true, 2), (73, true, 2), (74, true, 4), (75, true, 2), (77, true, 1), (79, true, 2), (80, true, 1), (81, true, 2), (83, true, 1), (84, true, 2), (87, true, 2), (88, true, 2), (89, true, 4), (91, true, 2), (93, true, 2), (95, true, 4), (97, true, 2), (100, true, 4), (102, true, 4), (105, true, 1), (106, true, 22), (107, true, 22), (108, true, 2), (109, true, 2), (110, true, 22), (111, true, 4), (112, false, 20), (113, true, 42), (114, true, 2), (115, true, 42), (116, true, 2), (118, true, 24), (119, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse260_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf521 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse260)
    (cert := [(0, true, 474), (1, true, 24), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (7, true, 24), (8, true, 24), (10, true, 22), (13, true, 22), (15, true, 24), (17, true, 24), (18, true, 24), (20, true, 22), (21, true, 22), (24, true, 22), (25, true, 22), (27, true, 2), (28, true, 24), (29, true, 16), (30, true, 4), (32, true, 666), (34, true, 450), (35, true, 24), (36, true, 24), (37, true, 24), (38, true, 24), (40, true, 22), (41, true, 24), (42, true, 24), (44, true, 2), (46, true, 24), (47, true, 24), (48, true, 24), (49, true, 474), (50, true, 22), (52, true, 24), (53, true, 24), (54, true, 22), (56, true, 22), (58, true, 22), (60, true, 46), (63, true, 24), (64, true, 192), (66, true, 24), (68, true, 24), (69, true, 22), (70, true, 22), (71, true, 22), (72, true, 22), (74, true, 46), (76, true, 24), (78, true, 24), (79, true, 22), (81, true, 48), (82, true, 24), (85, true, 48), (86, true, 24), (87, true, 22), (88, true, 22), (89, true, 46), (90, true, 22), (92, true, 22), (94, true, 46), (96, true, 20), (98, true, 2), (99, true, 46), (101, true, 46), (103, true, 11), (104, true, 1), (106, true, 450), (107, true, 474), (108, true, 24), (109, true, 24), (110, true, 666), (111, true, 48), (112, false, 450), (114, true, 48), (115, true, 24), (116, true, 498), (118, true, 2), (119, true, 48), (120, false, 192)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse260_subset r hr


end ProofLab.Erdos1011N41
