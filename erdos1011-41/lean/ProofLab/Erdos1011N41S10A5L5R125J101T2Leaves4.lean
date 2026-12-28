import ProofLab.Erdos1011N41S10A5L5R125J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t2_sparse4)
    (cert := [(0, true, 1350), (1, true, 340), (2, true, 110), (3, true, 110), (4, true, 110), (5, true, 110), (6, true, 110), (7, true, 70), (8, true, 20), (9, true, 30), (10, true, 60), (11, true, 99), (12, true, 88), (13, true, 11), (15, true, 90), (16, true, 40), (17, true, 50), (18, true, 80), (19, true, 10), (20, true, 90), (23, true, 90), (24, true, 1350), (25, true, 1240), (26, true, 340), (27, true, 230), (31, true, 90), (32, true, 99), (33, true, 66), (34, true, 33), (35, true, 90), (36, true, 90), (37, true, 90), (38, true, 90), (40, true, 10), (41, true, 80), (42, true, 11), (43, true, 22), (44, true, 66), (45, true, 22), (46, true, 77), (47, true, 90), (48, true, 90), (49, true, 90), (50, true, 70), (51, true, 20), (54, true, 90), (55, true, 90), (56, true, 99), (57, true, 11), (58, true, 88), (59, true, 110), (60, true, 99), (61, true, 44), (62, true, 110), (63, true, 11), (64, true, 44), (65, true, 90), (66, true, 90), (68, true, 90), (69, true, 90), (70, true, 90), (73, true, 60), (74, true, 30), (75, true, 20), (76, true, 20), (77, true, 50), (78, true, 24), (79, true, 20), (80, true, 11), (81, true, 110), (82, true, 110), (83, true, 110), (84, true, 110), (85, true, 110), (86, true, 110), (87, true, 1350), (88, true, 340), (89, false, 1240), (90, false, 230)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R125J101t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t2_sparse4)
    (cert := [(0, true, 290), (2, true, 40), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 15), (8, true, 10), (9, true, 5), (10, true, 20), (11, true, 36), (12, true, 32), (13, true, 4), (14, true, 10), (15, true, 15), (16, true, 25), (18, true, 25), (21, true, 25), (22, true, 10), (23, true, 15), (24, true, 290), (25, true, 250), (28, true, 40), (29, true, 40), (30, true, 40), (31, true, 25), (32, true, 36), (33, true, 24), (34, true, 12), (35, true, 25), (36, true, 25), (37, true, 25), (39, true, 25), (41, true, 25), (42, true, 4), (43, true, 8), (44, true, 24), (45, true, 8), (46, true, 28), (47, true, 25), (48, true, 25), (49, true, 25), (51, true, 15), (52, true, 10), (53, true, 10), (54, true, 15), (55, true, 25), (56, true, 36), (57, true, 4), (58, true, 32), (59, true, 40), (60, true, 36), (61, true, 16), (62, true, 40), (63, true, 4), (64, true, 16), (65, true, 25), (67, true, 25), (68, true, 25), (69, true, 25), (71, true, 25), (72, true, 5), (73, true, 5), (74, true, 15), (77, true, 25), (78, true, 1), (79, true, 15), (80, true, 4), (81, true, 40), (82, true, 40), (83, true, 40), (84, true, 40), (85, true, 40), (86, true, 40), (87, true, 290), (89, false, 250), (90, true, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R125J101t2_sparse4_subset r hr


end ProofLab.Erdos1011N41
