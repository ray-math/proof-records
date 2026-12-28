import ProofLab.Erdos1011N41S10A5L5R127J101T7Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t7_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t7_sparse5)
    (cert := [(0, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (13, true, 2), (14, true, 2), (17, true, 1), (18, true, 1), (21, true, 1), (22, true, 2), (26, true, 2), (27, true, 2), (30, true, 2), (31, true, 20), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (38, true, 1), (40, true, 1), (42, true, 1), (43, true, 2), (46, true, 2), (48, true, 2), (51, true, 2), (53, true, 1), (55, true, 1), (59, true, 1), (60, true, 2), (63, true, 2), (65, true, 2), (68, true, 2), (69, true, 1), (70, true, 1), (72, true, 1), (74, true, 2), (76, true, 1), (77, true, 1), (79, true, 1), (83, true, 2), (84, true, 1), (86, true, 2), (89, true, 2), (91, true, 2), (93, true, 2), (98, true, 2), (101, true, 1), (102, true, 2), (103, true, 2), (106, true, 2), (107, true, 2), (108, true, 6), (111, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t7_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t7_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t7_sparse5)
    (cert := [(1, true, 42), (2, true, 42), (3, true, 42), (8, true, 42), (9, true, 42), (10, true, 42), (11, true, 12), (12, true, 22), (14, true, 2), (15, true, 20), (16, true, 24), (17, true, 30), (18, true, 42), (19, true, 12), (20, true, 54), (23, true, 22), (24, true, 16), (25, true, 6), (27, true, 22), (28, true, 10), (29, true, 12), (32, true, 42), (33, true, 42), (35, true, 204), (37, true, 22), (38, true, 18), (39, true, 36), (40, true, 54), (41, true, 174), (44, true, 22), (45, true, 22), (47, true, 20), (49, true, 2), (50, true, 8), (52, true, 14), (53, true, 12), (54, true, 42), (55, true, 12), (56, true, 42), (57, true, 42), (58, true, 12), (61, true, 2), (62, true, 20), (64, true, 22), (66, true, 22), (67, true, 22), (71, true, 108), (73, true, 4), (75, true, 18), (77, true, 18), (78, true, 42), (79, true, 42), (80, true, 6), (81, true, 42), (82, true, 12), (83, true, 108), (85, true, 54), (87, true, 22), (88, true, 2), (90, true, 20), (92, true, 22), (94, true, 18), (95, true, 4), (96, true, 20), (97, true, 2), (99, true, 22), (100, true, 5), (104, true, 42), (105, true, 42), (106, true, 42), (107, true, 42), (108, true, 246), (111, true, 42), (112, false, 228)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t7_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
