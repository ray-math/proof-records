import ProofLab.Erdos1011N41S10A5L5R125J101T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t2_sparse3)
    (cert := [(0, true, 1240), (3, true, 180), (4, true, 180), (5, true, 180), (7, true, 180), (8, true, 180), (9, true, 180), (10, true, 40), (11, true, 40), (13, true, 180), (14, true, 40), (15, true, 180), (16, true, 154), (17, true, 154), (18, true, 180), (19, true, 40), (20, true, 100), (21, true, 120), (22, true, 40), (25, true, 180), (26, true, 180), (28, true, 40), (29, true, 80), (30, true, 140), (31, true, 1240), (32, true, 1060), (35, true, 2680), (36, true, 220), (37, true, 154), (39, true, 154), (40, true, 220), (42, true, 220), (45, true, 220), (46, true, 220), (47, true, 220), (49, true, 154), (50, true, 154), (51, true, 220), (52, true, 220), (54, true, 220), (55, true, 220), (56, true, 220), (58, true, 220), (60, true, 154), (61, true, 142), (62, true, 26), (63, true, 180), (64, true, 26), (66, true, 154), (67, true, 26), (68, true, 38), (69, true, 26), (70, true, 26), (71, true, 26), (72, true, 180), (73, true, 26), (74, true, 26), (75, true, 220), (76, true, 220), (77, true, 220), (78, true, 220), (80, true, 180), (81, true, 40), (82, true, 60), (83, true, 20), (84, true, 140), (85, true, 220), (86, true, 77), (88, true, 33), (89, true, 180), (90, true, 180), (91, true, 180), (92, true, 180), (93, true, 180), (94, true, 180), (95, true, 1240), (96, false, 2680), (97, false, 1060)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R125J101t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t2_sparse3)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 14), (6, true, 12), (7, true, 26), (8, true, 26), (9, true, 26), (12, true, 6), (13, true, 14), (15, true, 20), (16, true, 26), (17, true, 26), (18, true, 18), (19, true, 2), (21, true, 20), (23, true, 8), (24, true, 6), (25, true, 6), (26, true, 14), (27, true, 6), (30, true, 20), (33, true, 26), (34, true, 26), (35, true, 246), (36, true, 20), (37, true, 26), (38, true, 14), (39, true, 12), (40, true, 20), (41, true, 2), (43, true, 12), (44, true, 6), (45, true, 20), (46, true, 20), (47, true, 20), (48, true, 26), (50, true, 26), (51, true, 20), (53, true, 20), (54, true, 20), (55, true, 20), (56, true, 20), (57, true, 10), (59, true, 10), (60, true, 26), (61, true, 12), (63, true, 26), (65, true, 14), (66, true, 26), (69, true, 14), (72, true, 26), (74, true, 12), (75, true, 20), (76, true, 20), (77, true, 20), (79, true, 20), (80, true, 20), (82, true, 6), (83, true, 14), (85, true, 20), (86, true, 7), (87, true, 6), (89, true, 26), (90, true, 26), (91, true, 26), (92, true, 26), (93, true, 26), (94, true, 26), (96, false, 246), (97, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R125J101t2_sparse3_subset r hr


end ProofLab.Erdos1011N41
