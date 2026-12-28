import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse40

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf80 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse40)
    (cert := [(0, true, 42), (1, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 42), (8, true, 42), (10, true, 2), (11, true, 18), (12, true, 20), (14, true, 42), (15, true, 42), (17, true, 42), (18, true, 20), (23, true, 20), (24, true, 20), (26, true, 20), (27, true, 42), (28, true, 42), (29, true, 42), (30, true, 42), (31, true, 168), (33, true, 4), (34, true, 16), (35, true, 42), (36, true, 42), (37, true, 42), (39, true, 20), (42, true, 20), (44, true, 20), (46, true, 2), (48, true, 18), (49, true, 42), (51, true, 42), (52, true, 126), (55, true, 20), (57, true, 2), (58, true, 14), (59, true, 4), (60, true, 20), (61, true, 20), (64, true, 42), (65, true, 42), (67, true, 20), (70, true, 84), (71, true, 42), (73, true, 84), (75, true, 42), (76, true, 2), (77, true, 18), (78, true, 20), (80, true, 2), (83, true, 18), (86, true, 8), (87, true, 4), (88, true, 8), (89, true, 20), (91, true, 20), (92, true, 1), (95, true, 42), (96, true, 42), (99, true, 42), (100, true, 42), (102, true, 252), (103, true, 42), (104, true, 42), (107, false, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse40_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf81 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse40)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 4), (11, true, 14), (13, true, 18), (14, true, 11), (15, true, 11), (16, true, 11), (19, true, 10), (20, true, 4), (21, true, 4), (22, true, 18), (25, true, 18), (26, true, 18), (27, true, 22), (28, true, 22), (29, true, 22), (30, true, 22), (31, true, 22), (32, true, 158), (33, true, 18), (35, true, 11), (36, true, 11), (38, true, 11), (40, true, 18), (41, true, 4), (43, true, 14), (45, true, 18), (47, true, 18), (49, true, 11), (50, true, 11), (53, true, 22), (54, true, 11), (56, true, 18), (57, true, 2), (58, true, 12), (59, true, 4), (60, true, 18), (62, true, 18), (63, true, 11), (64, true, 22), (66, true, 18), (68, true, 22), (69, true, 11), (72, true, 11), (74, true, 22), (77, true, 18), (79, true, 18), (81, true, 2), (82, true, 8), (84, true, 8), (85, true, 18), (90, true, 18), (93, true, 7), (94, true, 4), (97, true, 22), (98, true, 22), (99, true, 22), (100, true, 22), (102, true, 66), (103, true, 22), (104, true, 22), (107, true, 22), (108, false, 158)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse40_subset r hr


end ProofLab.Erdos1011N41
