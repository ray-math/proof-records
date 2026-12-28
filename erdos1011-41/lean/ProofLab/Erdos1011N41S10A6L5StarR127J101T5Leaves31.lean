import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse31

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf62 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(745, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(745, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse31)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 1), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 1), (11, true, 1), (13, true, 1), (17, true, 1), (19, true, 1), (20, true, 1), (28, true, 1), (30, true, 1), (31, true, 10), (33, true, 2), (37, true, 1), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 12), (43, true, 5), (44, true, 1), (45, true, 1), (47, true, 3), (58, true, 2), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 5), (63, true, 1), (64, true, 5), (65, true, 2), (66, true, 4), (67, true, 2), (73, true, 2), (74, true, 3), (79, true, 2), (80, true, 1), (81, true, 3), (87, true, 2), (90, true, 1), (91, true, 1), (94, true, 2), (96, true, 2), (99, true, 1), (100, true, 2), (101, true, 10), (102, true, 2), (103, true, 2), (104, false, 10), (109, true, 2), (111, false, 3), (112, true, 19), (113, true, 23)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse31_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf63 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse31)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (7, true, 8), (8, true, 8), (11, true, 8), (12, true, 8), (14, true, 1), (15, true, 4), (16, true, 5), (18, true, 4), (19, true, 4), (21, true, 4), (22, true, 5), (23, true, 2), (24, true, 3), (25, true, 2), (26, true, 3), (27, true, 5), (28, true, 3), (29, true, 2), (30, true, 8), (32, true, 8), (33, true, 156), (34, true, 107), (35, true, 41), (36, true, 5), (38, true, 4), (44, true, 4), (46, true, 4), (48, true, 8), (49, true, 8), (50, true, 4), (51, true, 8), (52, true, 4), (53, true, 5), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 13), (59, true, 4), (60, true, 4), (61, true, 4), (68, true, 5), (69, true, 5), (70, true, 5), (71, true, 5), (72, true, 13), (75, true, 4), (76, true, 8), (77, true, 5), (78, true, 4), (79, true, 8), (82, true, 4), (83, true, 8), (84, true, 5), (85, true, 5), (86, true, 13), (88, true, 5), (89, true, 5), (92, true, 13), (93, true, 5), (94, true, 13), (95, true, 13), (97, true, 1), (98, true, 3), (100, true, 8), (102, true, 115), (103, true, 49), (109, true, 164), (111, true, 32), (112, false, 107), (113, false, 41)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse31_subset r hr


end ProofLab.Erdos1011N41
