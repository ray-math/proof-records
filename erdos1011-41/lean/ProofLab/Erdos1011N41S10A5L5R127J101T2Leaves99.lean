import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse99

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf198 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse99)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 6), (4, true, 10), (5, true, 74), (8, true, 10), (11, true, 10), (12, true, 4), (13, true, 10), (15, true, 10), (16, true, 10), (20, true, 6), (21, true, 6), (22, true, 10), (24, true, 10), (25, true, 10), (26, true, 6), (27, true, 6), (28, true, 4), (29, true, 2), (30, true, 4), (31, true, 2), (32, true, 124), (33, true, 10), (37, true, 6), (38, true, 54), (39, true, 64), (43, true, 10), (45, true, 10), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 10), (53, true, 10), (54, true, 10), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 4), (59, true, 2), (60, true, 20), (63, true, 6), (64, true, 10), (65, true, 10), (66, true, 10), (70, true, 20), (71, true, 10), (72, true, 6), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 4), (77, true, 2), (78, true, 1), (79, true, 4), (80, true, 10), (81, true, 4), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (86, false, 124), (87, true, 10), (90, true, 54), (93, false, 74)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse99_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf199 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse99)
    (cert := [(0, true, 10), (2, true, 6), (6, true, 10), (7, true, 84), (9, true, 4), (10, true, 10), (13, true, 10), (14, true, 10), (15, true, 6), (17, true, 4), (18, true, 10), (19, true, 6), (21, true, 6), (22, true, 10), (23, true, 10), (25, true, 10), (26, true, 6), (27, true, 6), (28, true, 4), (29, true, 2), (30, true, 4), (31, true, 2), (32, true, 50), (33, true, 10), (34, true, 84), (35, true, 4), (36, true, 14), (37, true, 6), (38, true, 84), (40, true, 74), (41, true, 88), (42, true, 10), (44, true, 74), (45, true, 10), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 6), (51, true, 10), (52, true, 10), (54, true, 10), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 4), (59, true, 2), (61, true, 10), (62, true, 10), (63, true, 6), (64, true, 20), (67, true, 10), (68, true, 10), (69, true, 10), (71, true, 10), (72, true, 6), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 4), (77, true, 2), (78, true, 1), (79, true, 4), (80, true, 4), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (86, false, 50), (87, true, 10), (88, true, 84), (89, true, 4), (90, true, 84), (91, false, 14), (92, false, 74), (93, true, 152)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse99_subset r hr


end ProofLab.Erdos1011N41
