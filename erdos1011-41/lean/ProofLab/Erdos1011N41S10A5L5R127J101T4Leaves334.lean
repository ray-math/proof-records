import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse334

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf668 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse334)
    (cert := [(2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 14), (10, true, 4), (13, true, 18), (14, true, 22), (16, true, 22), (17, true, 22), (19, true, 18), (21, true, 18), (23, true, 8), (24, true, 4), (25, true, 2), (26, true, 4), (28, true, 4), (29, true, 10), (30, true, 4), (31, true, 158), (32, true, 22), (33, true, 22), (34, true, 22), (35, true, 88), (36, true, 22), (37, true, 18), (38, true, 22), (40, true, 22), (41, true, 66), (43, true, 18), (44, true, 18), (45, true, 18), (47, true, 10), (48, true, 8), (49, true, 22), (51, true, 22), (53, true, 22), (54, true, 18), (55, true, 18), (56, true, 18), (58, true, 18), (61, true, 44), (62, true, 18), (63, true, 22), (64, true, 22), (67, true, 22), (68, true, 44), (70, true, 22), (72, true, 18), (75, true, 18), (76, true, 18), (77, true, 4), (78, true, 14), (80, true, 18), (82, true, 7), (83, true, 4), (84, true, 22), (85, true, 22), (86, true, 22), (87, true, 22), (89, false, 158), (90, true, 22), (91, true, 22), (92, true, 132), (93, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse334_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf669 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse334)
    (cert := [(0, true, 22), (1, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (11, true, 18), (12, true, 4), (13, true, 14), (14, true, 22), (15, true, 22), (18, true, 22), (19, true, 18), (20, true, 4), (22, true, 14), (23, true, 18), (27, true, 6), (29, true, 12), (31, true, 158), (32, true, 22), (33, true, 22), (34, true, 22), (35, true, 88), (36, true, 22), (37, true, 18), (38, true, 22), (39, true, 22), (42, true, 22), (43, true, 18), (44, true, 18), (45, true, 18), (46, true, 16), (48, true, 2), (50, true, 22), (51, true, 22), (52, true, 66), (54, true, 18), (55, true, 18), (56, true, 18), (57, true, 18), (59, true, 22), (60, true, 22), (62, true, 18), (65, true, 44), (66, true, 22), (69, true, 44), (71, true, 22), (72, true, 18), (73, true, 8), (74, true, 10), (76, true, 18), (77, true, 8), (78, true, 10), (79, true, 4), (80, true, 4), (81, true, 10), (82, true, 7), (83, true, 4), (84, true, 22), (85, true, 22), (86, true, 22), (87, true, 22), (89, false, 158), (90, true, 22), (91, true, 22), (92, true, 132), (94, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse334_subset r hr


end ProofLab.Erdos1011N41
