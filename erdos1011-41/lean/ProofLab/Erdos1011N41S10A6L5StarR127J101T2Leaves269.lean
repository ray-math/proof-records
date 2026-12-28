import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse269

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf538 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse269)
    (cert := [(2, true, 3), (4, true, 3), (5, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 1), (14, true, 3), (15, true, 1), (16, true, 3), (17, true, 1), (18, true, 3), (19, true, 1), (24, true, 1), (25, true, 3), (26, true, 2), (27, true, 3), (28, true, 2), (30, true, 1), (33, true, 3), (34, true, 1), (35, true, 3), (36, true, 1), (37, true, 3), (38, true, 3), (41, true, 3), (42, true, 3), (43, true, 3), (44, true, 3), (45, true, 3), (46, true, 4), (47, true, 3), (49, true, 3), (50, true, 1), (51, true, 56), (55, true, 4), (57, true, 4), (59, true, 4), (64, true, 2), (66, true, 2), (70, true, 8), (74, true, 8), (75, true, 4), (78, true, 8), (79, true, 3), (80, true, 1), (84, true, 4), (88, true, 4), (91, true, 4), (93, true, 1), (94, true, 3), (95, true, 2), (97, true, 3), (98, true, 3), (99, true, 3), (100, true, 1), (101, true, 3), (102, true, 3), (105, false, 1), (108, true, 22), (110, true, 2), (112, true, 5), (114, true, 2), (115, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse269_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf539 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse269)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 1), (17, true, 1), (18, true, 1), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 4), (29, true, 2), (30, true, 38), (31, true, 40), (32, true, 2), (33, true, 1), (35, true, 2), (36, true, 1), (38, true, 1), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 20), (43, true, 2), (44, true, 2), (45, true, 2), (47, true, 2), (48, true, 2), (50, true, 4), (52, true, 20), (53, true, 18), (54, true, 1), (56, true, 1), (58, true, 1), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (65, true, 4), (67, true, 1), (68, true, 1), (69, true, 1), (71, true, 2), (72, true, 2), (73, true, 1), (76, true, 2), (77, true, 1), (81, true, 2), (82, true, 2), (83, true, 4), (85, true, 2), (86, true, 2), (87, true, 4), (89, true, 2), (90, true, 4), (92, true, 4), (96, true, 1), (97, true, 2), (99, true, 2), (100, true, 40), (101, true, 2), (105, false, 38), (107, true, 40), (108, true, 28), (112, true, 2), (113, true, 2), (115, true, 20), (116, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse269_subset r hr


end ProofLab.Erdos1011N41
