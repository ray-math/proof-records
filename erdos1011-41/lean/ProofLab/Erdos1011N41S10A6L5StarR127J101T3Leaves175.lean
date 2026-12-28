import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse175

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf350 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse175)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (3, true, 24), (6, true, 24), (7, true, 72), (8, true, 24), (11, true, 24), (13, true, 24), (16, true, 2), (17, true, 2), (19, true, 24), (21, true, 24), (24, true, 24), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (33, true, 26), (34, true, 24), (35, true, 24), (37, true, 270), (38, true, 48), (39, true, 48), (41, true, 22), (42, true, 2), (43, true, 150), (44, true, 24), (45, true, 24), (47, true, 24), (48, true, 24), (50, true, 150), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 26), (58, true, 24), (61, true, 24), (64, true, 24), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 12), (70, true, 14), (72, true, 24), (74, true, 24), (75, true, 2), (76, true, 24), (77, true, 24), (79, true, 24), (81, true, 48), (83, true, 24), (85, true, 2), (86, true, 2), (89, true, 26), (90, true, 2), (91, true, 2), (92, true, 6), (93, true, 20), (95, true, 2), (96, true, 26), (98, true, 26), (100, true, 1), (101, true, 11), (102, true, 24), (103, true, 24), (104, true, 24), (105, true, 24), (106, true, 24), (107, false, 48), (108, false, 150), (109, true, 294), (110, false, 48), (111, true, 22), (112, true, 150), (114, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse175_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf351 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse175)
    (cert := [(0, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 10), (12, true, 254), (14, true, 12), (15, true, 12), (18, true, 12), (19, true, 6), (20, true, 4), (21, true, 12), (22, true, 10), (23, true, 12), (24, true, 2), (25, true, 8), (30, true, 2), (31, true, 8), (32, true, 12), (35, true, 12), (36, true, 12), (37, true, 254), (40, true, 372), (46, true, 22), (47, true, 22), (49, true, 22), (50, true, 242), (56, true, 22), (57, true, 6), (58, true, 12), (59, true, 4), (60, true, 2), (61, true, 12), (62, true, 8), (63, true, 10), (64, true, 12), (69, true, 4), (71, true, 18), (73, true, 44), (78, true, 44), (80, true, 22), (82, true, 44), (83, true, 12), (84, true, 10), (87, true, 10), (88, true, 12), (94, true, 22), (97, true, 22), (99, true, 22), (101, true, 11), (102, true, 12), (103, true, 12), (104, true, 12), (108, false, 242), (109, true, 278), (111, false, 372)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse175_subset r hr


end ProofLab.Erdos1011N41
