import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse232

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf464 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse232)
    (cert := [(0, true, 34), (1, true, 38), (2, true, 38), (3, true, 38), (4, true, 38), (5, true, 38), (6, true, 38), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 42), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 12), (18, true, 30), (19, true, 19), (20, true, 4), (21, true, 19), (22, true, 19), (23, true, 4), (24, true, 4), (25, true, 42), (26, true, 4), (27, true, 4), (28, true, 42), (29, true, 4), (30, true, 42), (31, true, 30), (32, true, 12), (33, true, 38), (34, true, 292), (36, true, 38), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 42), (43, true, 19), (44, true, 4), (45, true, 19), (46, true, 19), (47, true, 4), (48, true, 4), (49, true, 42), (50, true, 4), (51, true, 4), (52, true, 42), (53, true, 4), (54, true, 42), (55, true, 42), (58, true, 19), (59, true, 4), (60, true, 19), (61, true, 19), (62, true, 4), (63, true, 4), (65, true, 42), (66, true, 4), (67, true, 4), (69, true, 42), (71, true, 4), (72, true, 10), (73, true, 10), (74, true, 22), (76, true, 42), (77, true, 4), (78, true, 38), (79, true, 19), (80, true, 4), (81, true, 42), (82, true, 19), (83, true, 38), (84, true, 38), (85, true, 19), (86, true, 4), (87, true, 42), (89, true, 42), (91, true, 4), (92, true, 42), (94, true, 42), (95, true, 24), (96, true, 18), (97, true, 4), (98, true, 15), (100, true, 38), (101, true, 38), (102, true, 38), (103, true, 38), (104, true, 38), (106, true, 38), (107, true, 19), (109, true, 38), (111, true, 19), (112, true, 38), (113, false, 422), (114, true, 38), (115, true, 38), (117, true, 38), (118, false, 292)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse232_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf465 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse232)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (12, true, 12), (17, true, 2), (18, true, 10), (19, true, 11), (21, true, 11), (22, true, 11), (25, true, 12), (28, true, 12), (30, true, 12), (32, true, 12), (33, true, 22), (35, true, 22), (36, true, 22), (42, true, 12), (43, true, 11), (45, true, 11), (46, true, 11), (49, true, 12), (52, true, 12), (54, true, 12), (56, true, 10), (57, true, 2), (58, true, 11), (60, true, 11), (61, true, 11), (64, true, 12), (68, true, 8), (70, true, 4), (73, true, 8), (74, true, 4), (75, true, 12), (78, true, 22), (79, true, 11), (81, true, 12), (82, true, 11), (83, true, 22), (84, true, 22), (85, true, 11), (87, true, 12), (88, true, 10), (90, true, 2), (92, true, 12), (93, true, 12), (95, true, 12), (98, true, 1), (99, true, 10), (100, true, 22), (101, true, 22), (102, true, 22), (103, true, 22), (104, true, 22), (106, true, 22), (107, true, 11), (109, true, 22), (111, true, 11), (112, true, 22), (113, false, 98), (114, true, 22), (115, true, 22), (117, true, 22), (118, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse232_subset r hr


end ProofLab.Erdos1011N41
