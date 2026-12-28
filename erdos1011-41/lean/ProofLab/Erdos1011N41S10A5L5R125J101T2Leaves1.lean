import ProofLab.Erdos1011N41S10A5L5R125J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t2_sparse1)
    (cert := [(0, true, 110), (1, true, 110), (2, true, 340), (3, true, 110), (4, true, 110), (5, true, 110), (6, true, 110), (8, true, 20), (9, true, 70), (10, true, 70), (11, true, 20), (12, true, 11), (13, true, 22), (14, true, 66), (15, true, 22), (16, true, 33), (17, true, 44), (18, true, 50), (19, true, 40), (20, true, 90), (21, true, 50), (22, true, 20), (23, true, 20), (24, true, 70), (25, true, 20), (26, true, 90), (27, true, 1240), (29, true, 110), (30, true, 340), (31, true, 230), (35, true, 90), (36, true, 99), (37, true, 11), (38, true, 88), (39, true, 90), (40, true, 90), (41, true, 60), (43, true, 30), (44, true, 90), (48, true, 90), (49, true, 99), (50, true, 77), (51, true, 22), (52, true, 90), (53, true, 90), (55, true, 90), (56, true, 90), (58, true, 90), (59, true, 90), (60, true, 88), (61, true, 11), (62, true, 110), (63, true, 11), (64, true, 88), (65, true, 99), (66, true, 99), (67, true, 110), (69, true, 30), (70, true, 60), (71, true, 90), (74, true, 90), (76, true, 90), (77, true, 90), (80, true, 90), (81, true, 10), (82, true, 80), (83, true, 24), (84, true, 20), (85, true, 11), (86, true, 110), (87, true, 110), (88, true, 110), (89, true, 110), (90, true, 110), (91, true, 110), (92, false, 1240), (95, false, 230), (96, true, 450)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R125J101t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t2_sparse1)
    (cert := [(0, true, 30), (1, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 15), (8, true, 5), (9, true, 5), (10, true, 20), (11, true, 5), (12, true, 3), (13, true, 6), (14, true, 18), (15, true, 6), (16, true, 9), (17, true, 12), (18, true, 15), (19, true, 10), (20, true, 25), (21, true, 20), (23, true, 5), (25, true, 25), (26, true, 25), (27, true, 250), (28, true, 70), (32, true, 30), (33, true, 30), (34, true, 100), (35, true, 25), (36, true, 27), (37, true, 3), (38, true, 24), (39, true, 25), (40, true, 25), (42, true, 25), (45, true, 5), (46, true, 10), (47, true, 10), (48, true, 25), (49, true, 27), (50, true, 21), (51, true, 6), (52, true, 25), (53, true, 25), (54, true, 25), (57, true, 25), (58, true, 25), (59, true, 25), (60, true, 24), (61, true, 3), (62, true, 30), (63, true, 3), (64, true, 24), (65, true, 27), (66, true, 27), (67, true, 30), (68, true, 25), (72, true, 15), (73, true, 10), (74, true, 25), (75, true, 25), (78, true, 20), (79, true, 5), (80, true, 25), (82, true, 25), (83, true, 7), (84, true, 5), (85, true, 3), (86, true, 100), (87, true, 30), (88, true, 30), (89, true, 30), (90, true, 30), (91, true, 30), (92, false, 250), (95, true, 160), (96, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R125J101t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
