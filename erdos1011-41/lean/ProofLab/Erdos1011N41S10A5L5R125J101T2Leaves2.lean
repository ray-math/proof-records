import ProofLab.Erdos1011N41S10A5L5R125J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t2_sparse2)
    (cert := [(1, true, 40), (2, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (8, true, 10), (9, true, 15), (10, true, 10), (11, true, 15), (13, true, 4), (14, true, 8), (15, true, 24), (17, true, 8), (18, true, 12), (19, true, 16), (20, true, 25), (23, true, 25), (25, true, 10), (26, true, 15), (29, true, 25), (31, true, 25), (33, true, 250), (37, true, 40), (38, true, 40), (39, true, 40), (40, true, 40), (41, true, 25), (43, true, 36), (45, true, 4), (46, true, 32), (48, true, 25), (49, true, 25), (50, true, 25), (52, true, 15), (53, true, 10), (55, true, 25), (56, true, 36), (59, true, 28), (60, true, 8), (61, true, 25), (62, true, 25), (63, true, 5), (64, true, 20), (67, true, 5), (68, true, 20), (69, true, 25), (70, true, 25), (71, true, 32), (72, true, 4), (73, true, 40), (74, true, 4), (78, true, 32), (80, true, 36), (81, true, 36), (82, true, 40), (84, true, 25), (86, true, 25), (87, true, 25), (88, true, 5), (89, true, 20), (90, true, 5), (92, true, 20), (93, true, 25), (94, true, 5), (96, true, 20), (97, true, 1), (98, true, 15), (99, true, 4), (100, true, 40), (101, true, 40), (102, true, 40), (103, true, 40), (104, true, 40), (105, true, 40), (106, false, 250), (109, true, 120), (110, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R125J101t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t2_sparse2)
    (cert := [(0, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (6, true, 20), (7, true, 20), (9, true, 15), (11, true, 10), (12, true, 5), (13, true, 18), (16, true, 8), (18, true, 10), (21, true, 15), (22, true, 10), (23, true, 5), (24, true, 5), (27, true, 10), (28, true, 5), (30, true, 10), (31, true, 10), (32, true, 5), (33, true, 150), (34, true, 20), (35, true, 20), (36, true, 20), (41, true, 15), (42, true, 12), (44, true, 6), (46, true, 16), (47, true, 2), (48, true, 15), (49, true, 15), (51, true, 15), (52, true, 5), (54, true, 10), (55, true, 15), (56, true, 12), (57, true, 6), (58, true, 8), (59, true, 10), (61, true, 15), (62, true, 15), (65, true, 15), (66, true, 15), (69, true, 15), (70, true, 15), (71, true, 18), (75, true, 2), (76, true, 2), (77, true, 20), (78, true, 14), (79, true, 4), (80, true, 14), (81, true, 20), (82, true, 18), (83, true, 15), (85, true, 15), (87, true, 15), (88, true, 10), (89, true, 5), (91, true, 10), (92, true, 5), (93, true, 15), (94, true, 5), (95, true, 10), (97, true, 3), (98, true, 5), (99, true, 2), (100, true, 20), (101, true, 20), (102, true, 20), (103, true, 20), (104, true, 20), (105, true, 20), (106, false, 150), (107, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R125J101t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
