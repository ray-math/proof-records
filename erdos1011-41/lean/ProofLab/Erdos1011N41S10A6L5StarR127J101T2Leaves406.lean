import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse406

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf812 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(760, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(760, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse406)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (14, true, 2), (15, true, 2), (19, true, 2), (23, true, 2), (27, true, 2), (28, true, 2), (30, true, 16), (31, true, 2), (32, true, 22), (33, true, 2), (34, true, 2), (35, true, 4), (36, true, 2), (37, true, 2), (40, true, 2), (42, true, 2), (43, true, 2), (44, true, 14), (48, true, 2), (50, true, 2), (52, true, 2), (54, true, 2), (55, true, 2), (57, true, 4), (59, true, 2), (60, true, 2), (62, true, 2), (66, true, 2), (67, true, 2), (69, true, 2), (71, true, 2), (73, true, 2), (75, true, 2), (77, true, 2), (80, true, 1), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (89, true, 16), (90, true, 2), (91, true, 22), (92, true, 4), (93, false, 6), (95, true, 2), (97, true, 2), (98, true, 4), (99, false, 4), (101, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse406_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf813 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(760, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(760, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse406)
    (cert := [(4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (13, true, 10), (15, true, 8), (16, true, 8), (17, true, 2), (18, true, 8), (19, true, 8), (20, true, 2), (21, true, 6), (22, true, 8), (23, true, 4), (24, true, 8), (25, true, 2), (26, true, 8), (29, true, 8), (37, true, 2), (38, true, 8), (39, true, 8), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 8), (45, true, 6), (46, true, 8), (47, true, 8), (48, true, 2), (49, true, 242), (51, true, 18), (53, true, 18), (54, true, 18), (56, true, 18), (58, true, 36), (61, true, 36), (63, true, 8), (64, true, 8), (65, true, 2), (68, true, 36), (69, true, 8), (70, true, 10), (71, true, 6), (72, true, 12), (74, true, 18), (76, true, 18), (78, true, 8), (79, true, 10), (80, true, 9), (81, true, 8), (82, true, 8), (85, true, 8), (86, true, 8), (88, true, 8), (93, false, 18), (95, true, 16), (98, true, 16), (99, false, 18), (101, true, 6), (102, false, 242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse406_subset r hr


end ProofLab.Erdos1011N41
