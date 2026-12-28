import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse199

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf398 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse199)
    (cert := [(0, true, 102), (4, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (15, true, 2), (16, true, 2), (19, true, 12), (20, true, 12), (24, true, 12), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 6), (30, true, 8), (34, true, 102), (35, true, 90), (36, true, 2), (39, true, 12), (40, true, 12), (41, true, 102), (42, true, 12), (43, true, 24), (48, true, 12), (49, true, 12), (50, true, 2), (51, true, 12), (52, true, 10), (53, true, 2), (54, true, 2), (55, true, 2), (57, true, 14), (59, true, 12), (61, true, 12), (63, true, 12), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (70, true, 14), (72, true, 12), (73, true, 12), (75, true, 2), (76, true, 24), (78, true, 12), (80, true, 12), (81, true, 12), (82, true, 2), (83, true, 2), (84, true, 14), (87, true, 2), (88, true, 2), (89, true, 14), (91, true, 2), (92, true, 14), (94, true, 6), (95, true, 8), (97, true, 1), (98, true, 5), (99, true, 102), (100, true, 12), (101, true, 90), (103, true, 12), (104, true, 12), (105, true, 102), (107, true, 12), (108, false, 90), (111, false, 12), (114, true, 126), (117, true, 22), (120, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse199_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf399 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse199)
    (cert := [(1, true, 12), (2, true, 12), (3, true, 12), (5, true, 2), (6, true, 12), (8, true, 12), (10, true, 12), (12, true, 12), (13, true, 12), (14, true, 10), (17, true, 6), (18, true, 12), (19, true, 4), (20, true, 2), (21, true, 12), (22, true, 8), (23, true, 10), (24, true, 12), (31, true, 10), (32, true, 12), (33, true, 12), (34, true, 12), (37, true, 6), (38, true, 12), (39, true, 4), (40, true, 12), (44, true, 10), (45, true, 12), (46, true, 2), (47, true, 12), (48, true, 8), (49, true, 12), (51, true, 12), (52, true, 12), (56, true, 12), (57, true, 10), (58, true, 296), (60, true, 22), (62, true, 22), (64, true, 22), (69, true, 10), (71, true, 12), (74, true, 44), (77, true, 44), (79, true, 22), (81, true, 44), (85, true, 2), (86, true, 20), (90, true, 22), (93, true, 22), (96, true, 22), (98, true, 11), (99, true, 12), (102, true, 12), (103, true, 12), (105, true, 24), (107, true, 12), (111, false, 22), (114, true, 12), (117, true, 24), (121, false, 296)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse199_subset r hr


end ProofLab.Erdos1011N41
