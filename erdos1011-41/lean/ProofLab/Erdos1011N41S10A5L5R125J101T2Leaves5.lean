import ProofLab.Erdos1011N41S10A5L5R125J101T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t2_sparse5)
    (cert := [(0, true, 78), (1, true, 78), (5, true, 78), (6, true, 26), (7, true, 78), (8, true, 78), (9, true, 52), (10, true, 32), (13, true, 32), (15, true, 78), (16, true, 52), (18, true, 26), (19, true, 78), (22, true, 26), (25, true, 32), (26, true, 14), (28, true, 18), (29, true, 32), (31, true, 32), (33, true, 32), (34, true, 78), (35, true, 78), (36, true, 572), (39, true, 78), (40, true, 32), (42, true, 130), (44, true, 78), (45, true, 52), (47, true, 32), (48, true, 32), (51, true, 32), (52, true, 14), (53, true, 18), (54, true, 14), (56, true, 18), (58, true, 130), (59, true, 52), (61, true, 78), (62, true, 30), (63, true, 2), (66, true, 32), (67, true, 30), (68, true, 2), (69, true, 32), (72, true, 32), (74, true, 18), (75, true, 14), (76, true, 130), (78, true, 260), (79, true, 26), (81, true, 78), (82, true, 26), (84, true, 78), (85, true, 78), (86, true, 26), (87, true, 78), (88, true, 32), (90, true, 32), (91, true, 32), (93, true, 4), (94, true, 28), (95, true, 28), (96, true, 4), (100, true, 32), (102, true, 14), (103, true, 6), (104, true, 12), (105, true, 32), (106, true, 33), (107, true, 78), (108, true, 78), (109, true, 78), (110, true, 78), (111, true, 78), (112, true, 78), (114, true, 78), (115, true, 156), (116, false, 572)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R125J101t2_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t2_sparse5)
    (cert := [(2, true, 24), (3, true, 719), (4, true, 15), (5, true, 24), (7, true, 24), (8, true, 24), (9, true, 64), (11, true, 9), (12, true, 9), (14, true, 16), (15, true, 24), (16, true, 24), (17, true, 24), (18, true, 24), (19, true, 8), (20, true, 24), (21, true, 24), (22, true, 8), (23, true, 6), (24, true, 3), (27, true, 9), (30, true, 9), (31, true, 6), (32, true, 3), (33, true, 9), (34, true, 24), (35, true, 24), (37, true, 631), (38, true, 695), (39, true, 24), (40, true, 9), (41, true, 88), (43, true, 88), (46, true, 9), (49, true, 9), (50, true, 9), (52, true, 9), (54, true, 6), (55, true, 3), (57, true, 88), (60, true, 88), (62, true, 3), (64, true, 6), (65, true, 9), (68, true, 9), (70, true, 9), (71, true, 6), (73, true, 3), (74, true, 9), (76, true, 88), (77, true, 176), (79, true, 16), (80, true, 24), (82, true, 24), (83, true, 24), (85, true, 176), (89, true, 9), (90, true, 9), (92, true, 9), (93, true, 9), (95, true, 6), (97, true, 3), (98, true, 6), (99, true, 3), (101, true, 9), (105, true, 9), (106, true, 35), (107, true, 24), (108, true, 24), (109, true, 24), (110, true, 24), (111, true, 24), (112, true, 24), (114, true, 24), (115, true, 48), (116, true, 631), (117, false, 695)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R125J101t2_sparse5_subset r hr


end ProofLab.Erdos1011N41
