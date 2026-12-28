import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse116

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf232 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse116)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (16, true, 2), (17, true, 1), (20, true, 1), (21, true, 1), (23, true, 2), (25, true, 2), (27, true, 2), (31, true, 2), (33, true, 4), (35, true, 44), (36, true, 22), (37, true, 46), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 20), (46, true, 1), (47, true, 2), (48, true, 22), (49, true, 1), (51, true, 1), (52, true, 2), (53, true, 2), (55, true, 2), (56, true, 2), (57, true, 4), (59, true, 1), (62, true, 1), (63, true, 1), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 4), (70, true, 2), (71, true, 1), (73, true, 2), (75, true, 1), (76, true, 1), (77, true, 1), (79, true, 1), (80, true, 2), (83, true, 2), (84, true, 2), (85, true, 4), (86, true, 2), (89, true, 2), (90, true, 4), (93, true, 2), (94, true, 4), (95, true, 4), (98, true, 1), (100, true, 2), (101, true, 46), (102, true, 2), (103, true, 2), (104, false, 44), (109, true, 22), (110, true, 48), (112, false, 20), (113, true, 4), (114, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse116_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf233 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse116)
    (cert := [(0, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 26), (10, true, 26), (11, true, 26), (12, true, 26), (14, true, 20), (15, true, 20), (18, true, 26), (19, true, 26), (22, true, 26), (24, true, 20), (26, true, 20), (28, true, 6), (29, true, 14), (30, true, 8), (32, true, 12), (34, true, 46), (35, true, 508), (37, true, 534), (38, true, 26), (41, true, 20), (43, true, 26), (44, true, 208), (45, true, 26), (46, true, 26), (50, true, 26), (51, true, 26), (52, true, 20), (54, true, 20), (55, true, 20), (56, true, 20), (57, true, 46), (58, true, 182), (60, true, 26), (61, true, 26), (64, true, 26), (65, true, 20), (66, true, 20), (67, true, 20), (68, true, 20), (69, true, 46), (72, true, 52), (74, true, 20), (77, true, 52), (78, true, 26), (79, true, 26), (81, true, 26), (82, true, 26), (83, true, 20), (84, true, 20), (85, true, 46), (87, true, 20), (88, true, 2), (89, true, 18), (91, true, 42), (92, true, 4), (93, true, 20), (94, true, 46), (95, true, 46), (96, true, 10), (97, true, 3), (99, true, 26), (101, true, 534), (102, true, 26), (103, true, 26), (104, false, 508), (110, true, 560), (112, true, 260), (113, false, 182)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse116_subset r hr


end ProofLab.Erdos1011N41
