import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse162

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf324 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse162)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (13, true, 2), (14, true, 1), (16, true, 1), (18, true, 1), (19, true, 2), (23, true, 2), (26, true, 2), (29, true, 2), (31, true, 4), (32, true, 38), (33, true, 2), (34, true, 2), (35, true, 1), (38, true, 24), (39, true, 1), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 24), (45, true, 1), (46, true, 1), (48, true, 1), (49, true, 2), (50, true, 40), (52, true, 2), (53, true, 22), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 4), (61, true, 1), (63, true, 1), (65, true, 1), (67, true, 2), (68, true, 2), (70, true, 2), (71, true, 2), (72, true, 4), (73, true, 2), (75, true, 1), (76, true, 2), (77, true, 1), (78, true, 1), (79, true, 1), (81, true, 2), (82, true, 1), (85, true, 2), (86, true, 2), (87, true, 4), (89, true, 2), (90, true, 2), (91, true, 4), (93, true, 2), (96, true, 4), (97, true, 4), (100, true, 1), (101, true, 2), (102, true, 40), (103, true, 2), (104, true, 2), (105, false, 38), (107, true, 2), (108, true, 24), (110, true, 1), (111, true, 42), (112, true, 3), (113, true, 28), (114, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse162_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf325 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse162)
    (cert := [(0, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 24), (10, true, 22), (12, true, 22), (15, true, 24), (17, true, 24), (18, true, 24), (20, true, 22), (21, true, 14), (22, true, 4), (24, true, 4), (25, true, 22), (27, true, 2), (28, true, 20), (30, true, 46), (32, true, 426), (34, true, 24), (35, true, 24), (36, true, 24), (37, true, 216), (39, true, 24), (40, true, 22), (41, true, 24), (44, true, 24), (46, true, 24), (47, true, 24), (49, true, 24), (50, true, 450), (51, true, 24), (52, true, 22), (54, true, 2), (55, true, 24), (56, true, 22), (57, true, 22), (58, true, 22), (59, true, 46), (60, true, 192), (62, true, 24), (64, true, 24), (66, true, 24), (67, true, 22), (68, true, 22), (69, true, 22), (71, true, 22), (72, true, 46), (74, true, 24), (75, true, 24), (76, true, 22), (79, true, 48), (80, true, 24), (83, true, 48), (84, true, 24), (85, true, 22), (86, true, 22), (87, true, 46), (88, true, 22), (90, true, 22), (91, true, 46), (92, true, 2), (94, true, 20), (95, true, 46), (97, true, 46), (98, true, 11), (99, true, 1), (101, true, 24), (102, true, 450), (103, true, 24), (104, true, 24), (105, false, 426), (108, true, 216), (110, true, 24), (111, true, 498), (112, true, 72), (113, true, 24), (114, true, 26), (115, false, 192)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse162_subset r hr


end ProofLab.Erdos1011N41
