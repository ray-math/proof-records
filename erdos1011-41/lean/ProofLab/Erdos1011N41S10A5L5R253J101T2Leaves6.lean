import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse6)
    (cert := [(0, true, 15), (1, true, 15), (2, true, 15), (5, true, 15), (6, true, 15), (8, true, 15), (9, true, 15), (10, true, 15), (11, true, 15), (12, true, 15), (13, true, 15), (14, true, 1), (16, true, 15), (17, true, 15), (18, true, 15), (19, true, 15), (20, true, 1), (22, true, 1), (23, true, 1), (25, true, 1), (26, true, 1), (28, true, 13), (29, true, 13), (30, true, 5), (32, true, 15), (33, true, 15), (34, true, 115), (35, true, 30), (36, true, 165), (39, true, 30), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (45, true, 1), (46, true, 31), (48, true, 15), (49, true, 15), (50, true, 90), (54, true, 1), (55, true, 15), (56, true, 15), (57, true, 60), (59, true, 30), (61, true, 60), (62, true, 1), (64, true, 1), (65, true, 1), (66, true, 31), (67, true, 1), (68, true, 1), (70, true, 1), (71, true, 31), (72, true, 1), (75, true, 13), (76, true, 6), (78, true, 12), (79, true, 14), (80, true, 14), (82, true, 3), (84, true, 31), (85, true, 30), (87, true, 60), (88, true, 30), (90, true, 30), (92, true, 1), (93, true, 14), (94, true, 15), (95, true, 15), (96, true, 14), (97, true, 15), (98, true, 15), (99, true, 15), (102, false, 90), (103, false, 115), (104, false, 165)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse6)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 60), (8, true, 30), (9, true, 30), (10, true, 30), (15, true, 8), (17, true, 30), (18, true, 30), (20, true, 8), (21, true, 8), (23, true, 2), (24, true, 6), (25, true, 8), (27, true, 8), (29, true, 30), (31, true, 8), (33, true, 30), (34, true, 230), (35, true, 30), (37, true, 180), (38, true, 150), (40, true, 8), (41, true, 8), (42, true, 8), (44, true, 8), (45, true, 8), (46, true, 38), (47, true, 90), (49, true, 30), (50, true, 150), (51, true, 30), (52, true, 180), (53, true, 30), (54, true, 8), (55, true, 30), (57, true, 60), (58, true, 30), (60, true, 60), (63, true, 8), (64, true, 8), (65, true, 8), (66, true, 38), (67, true, 8), (69, true, 8), (70, true, 8), (71, true, 38), (73, true, 8), (74, true, 20), (75, true, 6), (77, true, 12), (81, true, 2), (82, true, 6), (83, true, 30), (84, true, 38), (85, true, 30), (86, true, 30), (87, true, 30), (88, true, 30), (89, true, 30), (91, true, 4), (93, true, 11), (94, true, 30), (95, true, 30), (96, true, 30), (97, true, 22), (98, true, 30), (99, true, 30), (100, true, 240), (101, true, 90), (102, false, 150), (103, false, 230), (104, true, 180), (105, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse6_subset r hr


end ProofLab.Erdos1011N41
