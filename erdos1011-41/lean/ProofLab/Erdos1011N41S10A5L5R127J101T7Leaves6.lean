import ProofLab.Erdos1011N41S10A5L5R127J101T7Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t7_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t7_sparse6)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (8, true, 22), (9, true, 2), (11, true, 20), (12, true, 21), (13, true, 21), (15, true, 21), (16, true, 22), (19, true, 16), (20, true, 6), (21, true, 22), (24, true, 10), (25, true, 12), (27, true, 42), (28, true, 42), (29, true, 21), (32, true, 22), (34, true, 21), (38, true, 21), (39, true, 42), (40, true, 42), (41, true, 42), (42, true, 22), (43, true, 22), (45, true, 20), (48, true, 2), (49, true, 8), (51, true, 14), (52, true, 21), (53, true, 21), (55, true, 21), (57, true, 2), (58, true, 20), (60, true, 22), (61, true, 22), (64, true, 22), (65, true, 42), (66, true, 21), (68, true, 4), (71, true, 18), (72, true, 21), (73, true, 42), (75, true, 21), (76, true, 42), (78, true, 22), (79, true, 2), (80, true, 20), (81, true, 22), (83, true, 18), (85, true, 4), (86, true, 20), (87, true, 2), (88, true, 11), (89, true, 10), (90, true, 42), (91, true, 42), (92, true, 42), (93, true, 42), (94, true, 63), (97, true, 42), (98, true, 105)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t7_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t7_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t7_sparse6)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 20), (10, true, 20), (12, true, 21), (13, true, 21), (14, true, 21), (17, true, 20), (18, true, 10), (19, true, 10), (21, true, 16), (22, true, 2), (23, true, 2), (26, true, 20), (28, true, 42), (29, true, 42), (30, true, 42), (31, true, 20), (33, true, 21), (35, true, 42), (36, true, 42), (37, true, 42), (38, true, 21), (39, true, 21), (42, true, 20), (44, true, 20), (46, true, 16), (47, true, 4), (50, true, 18), (51, true, 2), (52, true, 21), (54, true, 21), (55, true, 21), (56, true, 20), (59, true, 20), (62, true, 20), (63, true, 20), (65, true, 21), (67, true, 42), (68, true, 16), (69, true, 2), (70, true, 2), (72, true, 42), (73, true, 21), (74, true, 21), (75, true, 42), (77, true, 12), (78, true, 8), (80, true, 20), (82, true, 20), (84, true, 20), (86, true, 2), (87, true, 18), (88, true, 10), (89, true, 11), (90, true, 42), (91, true, 42), (92, true, 42), (93, true, 42), (94, true, 126), (96, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t7_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
