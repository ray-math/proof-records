import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse128

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf256 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse128)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 6), (4, true, 8), (6, true, 14), (8, true, 14), (9, true, 14), (10, true, 78), (12, true, 14), (13, true, 14), (15, true, 6), (16, true, 2), (17, true, 4), (20, true, 14), (21, true, 14), (25, true, 14), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 14), (31, true, 6), (33, true, 140), (34, true, 114), (35, true, 6), (36, true, 14), (38, true, 64), (42, true, 14), (45, true, 14), (46, true, 154), (47, true, 50), (48, true, 6), (49, true, 14), (50, true, 128), (51, true, 6), (52, true, 6), (53, true, 6), (55, true, 20), (58, true, 14), (59, true, 14), (61, true, 14), (63, true, 6), (64, true, 6), (65, true, 6), (66, true, 6), (67, true, 20), (69, true, 14), (70, true, 14), (72, true, 6), (73, true, 28), (75, true, 14), (77, true, 28), (79, true, 14), (81, true, 6), (82, true, 6), (83, true, 20), (86, true, 6), (87, true, 6), (89, true, 20), (91, true, 2), (92, true, 4), (93, true, 20), (95, true, 20), (97, true, 3), (98, true, 4), (99, true, 114), (100, true, 154), (101, true, 14), (102, true, 14), (103, true, 8), (104, false, 140), (108, false, 114), (110, true, 218), (111, true, 142), (114, false, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse128_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf257 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse128)
    (cert := [(0, true, 12), (1, true, 12), (3, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 10), (18, true, 2), (19, true, 12), (20, true, 8), (21, true, 6), (22, true, 12), (23, true, 4), (24, true, 10), (25, true, 12), (31, true, 10), (32, true, 12), (36, true, 10), (37, true, 12), (39, true, 6), (40, true, 12), (41, true, 4), (42, true, 2), (43, true, 12), (44, true, 8), (45, true, 12), (46, true, 12), (49, true, 12), (50, true, 12), (54, true, 10), (56, true, 12), (57, true, 348), (58, true, 22), (60, true, 22), (62, true, 22), (68, true, 22), (71, true, 44), (74, true, 44), (76, true, 22), (78, true, 44), (79, true, 12), (80, true, 10), (84, true, 2), (85, true, 20), (88, true, 2), (90, true, 20), (94, true, 22), (96, true, 22), (98, true, 11), (99, true, 12), (100, true, 12), (102, true, 12), (110, true, 24), (111, true, 24), (115, false, 348)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse128_subset r hr


end ProofLab.Erdos1011N41
