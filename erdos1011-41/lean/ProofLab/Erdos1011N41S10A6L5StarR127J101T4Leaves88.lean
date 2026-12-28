import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse88

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf176 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse88)
    (cert := [(0, true, 212), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 10), (13, true, 10), (14, true, 12), (16, true, 12), (17, true, 12), (19, true, 10), (21, true, 10), (22, true, 2), (23, true, 6), (24, true, 2), (25, true, 10), (28, true, 2), (29, true, 20), (30, true, 296), (31, true, 212), (32, true, 200), (33, true, 10), (34, true, 12), (36, true, 2), (37, true, 12), (38, true, 12), (39, true, 12), (40, true, 10), (41, true, 12), (42, true, 12), (43, true, 12), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 22), (49, true, 12), (50, true, 84), (53, true, 12), (55, true, 12), (56, true, 10), (57, true, 10), (58, true, 10), (59, true, 10), (61, true, 22), (64, true, 24), (65, true, 10), (69, true, 24), (70, true, 12), (71, true, 12), (73, true, 12), (74, true, 12), (75, true, 10), (76, true, 4), (77, true, 6), (78, true, 22), (79, true, 10), (80, true, 10), (82, true, 22), (83, true, 10), (84, true, 22), (87, true, 5), (88, true, 1), (91, true, 212), (92, true, 200), (93, true, 12), (94, true, 12), (95, true, 12), (96, false, 22), (97, true, 508), (98, false, 200), (99, true, 12), (103, true, 2), (104, true, 36), (105, false, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse88_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf177 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse88)
    (cert := [(0, true, 44), (1, true, 3), (2, true, 6), (3, true, 6), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 1), (12, true, 1), (14, true, 3), (15, true, 3), (17, true, 3), (18, true, 1), (20, true, 1), (22, true, 1), (26, true, 1), (27, true, 2), (28, true, 5), (30, true, 44), (31, true, 44), (32, true, 38), (33, true, 1), (35, true, 3), (36, true, 5), (37, true, 3), (38, true, 3), (39, true, 6), (40, true, 1), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 7), (48, true, 3), (51, true, 6), (52, true, 6), (53, true, 3), (54, true, 3), (56, true, 1), (57, true, 1), (58, true, 1), (60, true, 1), (61, true, 7), (62, true, 6), (63, true, 3), (65, true, 1), (66, true, 3), (67, true, 3), (68, true, 3), (71, true, 6), (72, true, 3), (75, true, 1), (77, true, 1), (78, true, 7), (79, true, 1), (81, true, 1), (82, true, 7), (83, true, 1), (85, true, 5), (86, true, 2), (89, true, 1), (90, true, 2), (91, true, 44), (92, true, 38), (93, true, 6), (94, true, 6), (96, false, 7), (97, true, 88), (98, false, 38), (99, true, 6), (103, true, 5), (104, true, 18), (105, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse88_subset r hr


end ProofLab.Erdos1011N41
