import ProofLab.Erdos1011N41S10A6L5StarR125J101T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6)
    (cert := [(0, true, 2), (1, true, 130), (2, true, 130), (4, true, 50), (5, true, 52), (6, true, 130), (7, true, 130), (8, true, 52), (9, true, 130), (10, true, 130), (12, true, 104), (13, true, 130), (14, true, 130), (15, true, 20), (16, true, 14), (17, true, 6), (18, true, 78), (20, true, 78), (22, true, 14), (23, true, 6), (24, true, 20), (25, true, 20), (26, true, 20), (27, true, 20), (29, true, 40), (30, true, 110), (31, true, 130), (32, true, 130), (34, true, 1290), (36, true, 20), (38, true, 78), (39, true, 26), (40, true, 52), (41, true, 20), (42, true, 20), (43, true, 20), (44, true, 20), (45, true, 150), (47, true, 78), (48, true, 78), (50, true, 130), (51, true, 1420), (52, true, 130), (53, true, 20), (54, true, 20), (55, true, 20), (56, true, 20), (59, true, 150), (60, true, 20), (61, true, 52), (63, true, 26), (64, true, 78), (66, true, 130), (68, true, 78), (69, true, 26), (71, true, 130), (72, true, 52), (73, true, 20), (74, true, 20), (75, true, 20), (77, true, 150), (78, true, 20), (79, true, 20), (80, true, 20), (81, true, 88), (82, true, 62), (83, true, 20), (85, true, 150), (87, true, 50), (88, true, 100), (90, true, 150), (92, true, 10), (93, true, 3), (94, true, 52), (95, true, 130), (96, true, 130), (97, true, 130), (98, true, 130), (99, true, 1420), (100, true, 130), (102, true, 130), (103, false, 20), (104, true, 130), (105, false, 20), (106, true, 1680), (107, false, 1290)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(841, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(841, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 1), (19, true, 2), (21, true, 2), (28, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (35, true, 2), (37, true, 2), (39, true, 2), (46, true, 2), (49, true, 2), (50, true, 2), (52, true, 2), (57, true, 1), (58, true, 1), (62, true, 2), (65, true, 2), (67, true, 2), (68, true, 2), (70, true, 2), (71, true, 2), (76, true, 2), (82, true, 2), (84, true, 2), (86, true, 2), (89, true, 1), (91, true, 1), (93, true, 1), (95, true, 2), (96, true, 2), (97, true, 2), (99, true, 2), (100, true, 2), (102, true, 2), (104, true, 4), (106, true, 4), (107, true, 2), (108, false, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_subset r hr


end ProofLab.Erdos1011N41
