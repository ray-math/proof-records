import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse167

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf334 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse167)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 2), (14, true, 3), (16, true, 5), (17, true, 8), (19, true, 8), (21, true, 8), (23, true, 2), (25, true, 3), (26, true, 5), (28, true, 5), (29, true, 5), (31, true, 6), (32, true, 3), (33, true, 1), (34, true, 3), (35, true, 49), (36, true, 107), (37, true, 57), (38, true, 115), (39, true, 8), (40, true, 5), (42, true, 8), (45, true, 8), (46, true, 8), (47, true, 24), (54, true, 5), (56, true, 5), (57, true, 5), (59, true, 5), (60, true, 13), (63, true, 8), (64, true, 8), (67, true, 8), (68, true, 32), (69, true, 8), (70, true, 24), (71, true, 8), (72, true, 32), (73, true, 5), (75, true, 5), (76, true, 5), (78, true, 5), (79, true, 13), (81, true, 16), (84, true, 5), (85, true, 16), (88, true, 8), (89, true, 16), (92, true, 5), (94, true, 5), (95, true, 13), (97, true, 5), (98, true, 5), (99, true, 13), (100, true, 5), (101, true, 13), (103, true, 13), (104, true, 1), (105, true, 3), (106, true, 107), (107, true, 57), (108, true, 8), (109, true, 8), (110, true, 8), (112, false, 107), (113, true, 172), (114, false, 49), (115, false, 8), (117, true, 8), (118, false, 24), (119, true, 104)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse167_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf335 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse167)
    (cert := [(0, true, 8), (2, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 32), (13, true, 3), (14, true, 2), (15, true, 2), (16, true, 3), (18, true, 8), (20, true, 8), (22, true, 8), (24, true, 5), (26, true, 5), (27, true, 4), (28, true, 1), (30, true, 5), (31, true, 4), (32, true, 3), (34, true, 6), (35, true, 155), (36, true, 25), (37, true, 163), (38, true, 33), (39, true, 8), (41, true, 5), (43, true, 8), (44, true, 8), (46, true, 8), (48, true, 32), (49, true, 32), (50, true, 24), (51, true, 24), (52, true, 32), (53, true, 32), (55, true, 5), (56, true, 5), (58, true, 5), (59, true, 5), (61, true, 13), (62, true, 8), (65, true, 8), (66, true, 8), (74, true, 5), (75, true, 5), (77, true, 5), (78, true, 5), (80, true, 13), (82, true, 8), (83, true, 8), (84, true, 5), (86, true, 16), (87, true, 8), (90, true, 16), (91, true, 24), (93, true, 5), (94, true, 5), (96, true, 13), (97, true, 5), (98, true, 5), (99, true, 13), (100, true, 5), (102, true, 13), (103, true, 13), (104, true, 1), (105, true, 3), (106, true, 33), (107, true, 163), (109, true, 8), (112, false, 25), (113, true, 196), (114, false, 155), (115, false, 32), (117, true, 8), (118, true, 176)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse167_subset r hr


end ProofLab.Erdos1011N41
