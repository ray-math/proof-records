import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse163

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf326 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse163)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (4, true, 12), (8, true, 12), (10, true, 12), (11, true, 12), (15, true, 2), (16, true, 2), (19, true, 6), (21, true, 6), (23, true, 6), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (32, true, 10), (33, true, 4), (35, true, 78), (37, true, 12), (38, true, 6), (39, true, 6), (40, true, 12), (43, true, 2), (45, true, 12), (46, true, 6), (48, true, 6), (50, true, 6), (52, true, 12), (53, true, 90), (54, true, 12), (55, true, 2), (56, true, 10), (57, true, 12), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 14), (63, true, 12), (64, true, 12), (66, true, 6), (69, true, 6), (72, true, 6), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (79, true, 14), (80, true, 6), (81, true, 12), (83, true, 2), (84, true, 6), (85, true, 6), (86, true, 6), (89, true, 6), (90, true, 12), (93, true, 2), (94, true, 2), (95, true, 14), (97, true, 2), (98, true, 2), (100, true, 14), (103, true, 2), (104, true, 10), (105, true, 4), (107, true, 14), (110, true, 1), (111, true, 5), (112, true, 12), (114, true, 90), (115, true, 12), (116, true, 12), (117, false, 78), (120, true, 12), (123, true, 114), (124, true, 24), (125, true, 12), (126, true, 22), (127, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse163_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf327 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse163)
    (cert := [(0, true, 12), (3, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (12, true, 10), (13, true, 12), (14, true, 12), (17, true, 12), (18, true, 10), (20, true, 12), (21, true, 6), (22, true, 4), (23, true, 12), (24, true, 2), (25, true, 8), (30, true, 8), (31, true, 2), (34, true, 12), (36, true, 12), (40, true, 12), (41, true, 12), (42, true, 12), (44, true, 360), (47, true, 22), (49, true, 22), (51, true, 22), (62, true, 22), (65, true, 2), (66, true, 12), (67, true, 8), (68, true, 6), (69, true, 12), (70, true, 4), (71, true, 10), (72, true, 12), (77, true, 10), (78, true, 12), (82, true, 44), (87, true, 44), (88, true, 22), (91, true, 44), (92, true, 22), (96, true, 22), (99, true, 4), (101, true, 12), (102, true, 6), (106, true, 22), (108, true, 22), (109, true, 11), (113, true, 12), (114, true, 12), (115, true, 12), (116, true, 12), (119, true, 12), (120, true, 24), (121, true, 12), (124, false, 360)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse163_subset r hr


end ProofLab.Erdos1011N41
