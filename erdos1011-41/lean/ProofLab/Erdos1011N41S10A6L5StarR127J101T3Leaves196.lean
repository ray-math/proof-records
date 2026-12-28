import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse196

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf392 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse196)
    (cert := [(0, true, 282), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 84), (8, true, 12), (9, true, 12), (10, true, 10), (11, true, 2), (12, true, 8), (14, true, 12), (15, true, 12), (16, true, 12), (17, true, 12), (18, true, 12), (19, true, 12), (20, true, 10), (22, true, 10), (23, true, 2), (24, true, 2), (25, true, 6), (26, true, 10), (30, true, 28), (31, true, 6), (32, true, 270), (33, true, 72), (34, true, 84), (35, true, 10), (36, true, 12), (37, true, 12), (39, true, 2), (40, true, 390), (42, true, 24), (43, true, 24), (44, true, 12), (45, true, 438), (46, true, 12), (47, true, 10), (48, true, 12), (49, true, 12), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 34), (55, true, 24), (56, true, 108), (59, true, 24), (61, true, 24), (62, true, 10), (63, true, 10), (64, true, 10), (65, true, 10), (67, true, 34), (69, true, 48), (70, true, 10), (71, true, 24), (73, true, 24), (75, true, 24), (76, true, 48), (77, true, 10), (78, true, 10), (80, true, 34), (81, true, 10), (82, true, 10), (84, true, 34), (85, true, 10), (86, true, 34), (87, true, 34), (90, true, 5), (91, true, 7), (92, true, 282), (93, true, 12), (94, true, 282), (95, true, 12), (96, true, 12), (98, false, 72), (99, true, 462), (100, false, 270), (103, false, 24), (105, false, 84), (106, true, 392), (107, true, 24), (108, false, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse196_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf393 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse196)
    (cert := [(0, true, 90), (1, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 24), (8, true, 12), (10, true, 2), (11, true, 2), (13, true, 12), (17, true, 12), (18, true, 12), (20, true, 2), (21, true, 2), (23, true, 2), (27, true, 2), (28, true, 6), (29, true, 8), (32, true, 78), (33, true, 12), (34, true, 24), (35, true, 2), (38, true, 12), (39, true, 10), (41, true, 12), (43, true, 12), (44, true, 12), (45, true, 126), (47, true, 2), (48, true, 12), (49, true, 12), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 14), (54, true, 12), (57, true, 12), (58, true, 90), (59, true, 12), (60, true, 12), (62, true, 2), (63, true, 2), (64, true, 2), (66, true, 2), (67, true, 14), (68, true, 12), (69, true, 12), (70, true, 2), (71, true, 12), (72, true, 12), (74, true, 12), (76, true, 24), (77, true, 2), (79, true, 2), (80, true, 14), (81, true, 2), (83, true, 2), (84, true, 14), (85, true, 2), (86, true, 14), (88, true, 4), (89, true, 10), (90, true, 1), (91, true, 5), (92, true, 90), (93, true, 12), (94, true, 90), (95, true, 12), (98, false, 12), (99, true, 138), (100, false, 78), (103, false, 12), (105, false, 24), (106, true, 10), (107, true, 24), (108, true, 102)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse196_subset r hr


end ProofLab.Erdos1011N41
