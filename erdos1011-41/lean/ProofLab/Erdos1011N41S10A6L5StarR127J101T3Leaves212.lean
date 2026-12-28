import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse212

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf424 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse212)
    (cert := [(0, true, 20), (1, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (16, true, 1), (18, true, 1), (19, true, 1), (20, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (29, true, 4), (30, true, 22), (31, true, 20), (32, true, 42), (33, true, 2), (35, true, 1), (36, true, 2), (37, true, 22), (39, true, 1), (40, true, 1), (42, true, 2), (45, true, 1), (47, true, 41), (48, true, 2), (50, true, 2), (51, true, 40), (54, true, 2), (56, true, 2), (57, true, 2), (59, true, 4), (60, true, 1), (63, true, 1), (64, true, 1), (65, true, 2), (67, true, 2), (69, true, 2), (71, true, 2), (72, true, 4), (74, true, 2), (75, true, 2), (76, true, 1), (78, true, 2), (79, true, 2), (81, true, 2), (82, true, 1), (84, true, 2), (85, true, 1), (87, true, 2), (88, true, 2), (89, true, 4), (91, true, 2), (94, true, 2), (96, true, 4), (98, true, 2), (100, true, 4), (102, true, 4), (103, true, 1), (104, true, 20), (105, true, 2), (106, true, 22), (108, true, 2), (109, true, 2), (110, true, 22), (112, true, 2), (113, false, 20), (114, true, 44), (116, true, 42), (117, true, 4), (121, true, 24), (122, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse212_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf425 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse212)
    (cert := [(0, true, 20), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (14, true, 2), (15, true, 1), (17, true, 1), (19, true, 1), (21, true, 2), (22, true, 2), (24, true, 2), (26, true, 2), (28, true, 4), (31, true, 18), (33, true, 2), (34, true, 1), (36, true, 2), (37, true, 58), (38, true, 1), (41, true, 1), (42, true, 2), (43, true, 1), (44, true, 2), (45, true, 2), (46, true, 1), (47, true, 2), (48, true, 2), (49, true, 20), (50, true, 2), (52, true, 2), (53, true, 2), (55, true, 2), (57, true, 2), (58, true, 4), (61, true, 1), (62, true, 38), (63, true, 1), (64, true, 1), (66, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (73, true, 4), (75, true, 1), (77, true, 2), (78, true, 36), (80, true, 2), (82, true, 2), (83, true, 1), (86, true, 3), (87, true, 2), (88, true, 2), (90, true, 4), (92, true, 2), (93, true, 2), (95, true, 4), (97, true, 2), (99, true, 4), (101, true, 4), (103, true, 1), (104, true, 18), (106, true, 20), (107, true, 2), (108, true, 2), (112, true, 22), (113, false, 18), (114, true, 10), (117, true, 36), (121, true, 60), (122, true, 2), (123, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse212_subset r hr


end ProofLab.Erdos1011N41
