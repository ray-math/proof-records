import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse235

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf470 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse235)
    (cert := [(0, true, 22), (1, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (8, true, 22), (9, true, 22), (10, true, 22), (11, true, 22), (12, true, 2), (13, true, 2), (15, true, 11), (16, true, 11), (18, true, 11), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 24), (26, true, 22), (27, true, 22), (28, true, 22), (29, true, 204), (30, true, 2), (31, true, 22), (33, true, 11), (34, true, 22), (35, true, 206), (37, true, 11), (38, true, 11), (39, true, 20), (40, true, 2), (41, true, 184), (45, true, 2), (46, true, 2), (47, true, 2), (49, true, 24), (50, true, 11), (52, true, 11), (53, true, 11), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 8), (60, true, 16), (62, true, 11), (63, true, 22), (64, true, 2), (66, true, 22), (67, true, 11), (69, true, 11), (70, true, 22), (73, true, 2), (74, true, 2), (75, true, 16), (76, true, 8), (78, true, 2), (79, true, 2), (81, true, 24), (83, true, 2), (86, true, 24), (88, true, 24), (91, true, 1), (92, true, 10), (93, true, 22), (94, true, 22), (95, true, 22), (96, true, 22), (99, true, 20), (100, true, 66), (101, true, 204), (102, true, 22), (103, true, 228), (104, false, 184)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse235_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf471 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse235)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (14, true, 6), (17, true, 6), (19, true, 6), (24, true, 4), (26, true, 6), (27, true, 6), (28, true, 6), (31, true, 2), (32, true, 6), (34, true, 6), (36, true, 3), (38, true, 6), (39, true, 6), (42, true, 6), (43, true, 6), (44, true, 15), (48, true, 4), (51, true, 6), (52, true, 6), (54, true, 6), (60, true, 4), (61, true, 6), (62, true, 6), (65, true, 9), (67, true, 3), (68, true, 6), (69, true, 6), (71, true, 6), (72, true, 6), (77, true, 4), (80, true, 2), (82, true, 2), (84, true, 2), (85, true, 2), (87, true, 4), (89, true, 2), (90, true, 1), (94, true, 6), (95, true, 6), (96, true, 6), (99, true, 6), (100, true, 18), (102, true, 2), (103, true, 6), (104, true, 27), (106, false, 12), (107, false, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse235_subset r hr


end ProofLab.Erdos1011N41
