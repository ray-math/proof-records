import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse41

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf82 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse41)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 16), (9, true, 16), (10, true, 11), (11, true, 11), (13, true, 11), (16, true, 16), (17, true, 16), (20, true, 16), (21, true, 16), (23, true, 22), (24, true, 22), (25, true, 22), (26, true, 22), (27, true, 22), (28, true, 160), (29, true, 16), (30, true, 11), (31, true, 11), (32, true, 22), (33, true, 16), (35, true, 10), (36, true, 6), (37, true, 16), (38, true, 2), (39, true, 6), (40, true, 8), (41, true, 11), (42, true, 11), (44, true, 160), (45, true, 138), (51, true, 16), (52, true, 16), (53, true, 16), (56, true, 16), (57, true, 22), (58, true, 11), (59, true, 6), (60, true, 6), (61, true, 4), (62, true, 11), (63, true, 22), (64, true, 22), (66, true, 11), (69, true, 16), (71, true, 16), (72, true, 16), (75, true, 6), (76, true, 4), (77, true, 6), (78, true, 16), (80, true, 5), (81, true, 6), (83, true, 22), (84, true, 22), (85, true, 22), (86, true, 22), (88, true, 66), (89, true, 22), (90, true, 22), (91, true, 11), (93, true, 149), (94, true, 160), (95, false, 138)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse41_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf83 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse41)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 16), (8, true, 16), (10, true, 21), (11, true, 21), (12, true, 21), (14, true, 8), (15, true, 8), (17, true, 16), (18, true, 10), (19, true, 6), (22, true, 16), (23, true, 42), (24, true, 42), (25, true, 42), (26, true, 42), (27, true, 42), (29, true, 16), (30, true, 21), (31, true, 21), (32, true, 21), (33, true, 16), (34, true, 2), (35, true, 10), (36, true, 4), (37, true, 16), (38, true, 16), (41, true, 21), (42, true, 21), (43, true, 21), (46, true, 42), (47, true, 42), (48, true, 42), (49, true, 14), (50, true, 2), (52, true, 16), (54, true, 16), (55, true, 16), (57, true, 42), (58, true, 21), (59, true, 16), (62, true, 21), (63, true, 42), (64, true, 21), (65, true, 21), (66, true, 21), (67, true, 12), (68, true, 4), (70, true, 16), (73, true, 10), (74, true, 6), (76, true, 16), (79, true, 16), (81, true, 16), (82, true, 5), (83, true, 42), (84, true, 42), (85, true, 42), (86, true, 42), (88, true, 126), (89, true, 42), (90, true, 42), (95, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse41_subset r hr


end ProofLab.Erdos1011N41
