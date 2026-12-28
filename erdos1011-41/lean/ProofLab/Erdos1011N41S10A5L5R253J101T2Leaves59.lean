import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse59

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf118 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse59)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 2), (11, true, 5), (13, true, 5), (15, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (21, true, 2), (22, true, 6), (23, true, 6), (25, true, 5), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 50), (34, true, 10), (36, true, 5), (37, true, 5), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (44, true, 2), (45, true, 12), (46, true, 5), (47, true, 10), (48, true, 5), (49, true, 5), (51, true, 2), (52, true, 5), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (59, true, 10), (60, true, 5), (61, true, 2), (62, true, 2), (64, true, 2), (65, true, 12), (66, true, 2), (67, true, 2), (69, true, 2), (70, true, 12), (72, true, 2), (73, true, 12), (74, true, 6), (75, true, 6), (79, true, 8), (80, true, 4), (81, true, 5), (84, true, 5), (85, true, 10), (88, true, 2), (89, true, 3), (90, true, 10), (91, true, 8), (92, true, 10), (93, true, 10), (94, true, 10), (95, true, 10), (103, true, 20), (104, false, 50), (105, true, 10), (107, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse59_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf119 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse59)
    (cert := [(3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 2), (12, true, 5), (14, true, 5), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (21, true, 2), (22, true, 8), (23, true, 4), (24, true, 5), (26, true, 10), (27, true, 10), (28, true, 10), (33, true, 50), (34, true, 10), (35, true, 5), (38, true, 5), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (45, true, 12), (46, true, 5), (47, true, 10), (48, true, 5), (50, true, 5), (51, true, 2), (52, true, 5), (53, true, 5), (55, true, 10), (57, true, 5), (58, true, 10), (59, true, 5), (61, true, 2), (62, true, 2), (63, true, 2), (65, true, 12), (66, true, 2), (68, true, 2), (69, true, 2), (70, true, 12), (71, true, 2), (73, true, 12), (74, true, 4), (76, true, 2), (77, true, 6), (78, true, 8), (79, true, 4), (82, true, 5), (83, true, 5), (86, true, 10), (87, true, 10), (88, true, 2), (89, true, 3), (91, true, 8), (92, true, 10), (93, true, 10), (94, true, 10), (95, true, 10), (96, true, 5), (101, true, 10), (103, true, 15), (104, false, 50), (105, true, 10), (106, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse59_subset r hr


end ProofLab.Erdos1011N41
