import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse42

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf84 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse42)
    (cert := [(2, true, 22), (3, true, 11), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 2), (11, true, 12), (12, true, 14), (13, true, 11), (14, true, 11), (15, true, 11), (16, true, 14), (17, true, 14), (18, true, 6), (19, true, 8), (20, true, 10), (21, true, 4), (22, true, 11), (23, true, 22), (24, true, 22), (25, true, 22), (26, true, 22), (27, true, 22), (28, true, 22), (29, true, 129), (31, true, 14), (33, true, 11), (34, true, 11), (35, true, 11), (36, true, 14), (39, true, 14), (40, true, 14), (42, true, 14), (43, true, 11), (44, true, 11), (46, true, 11), (48, true, 14), (51, true, 14), (52, true, 14), (55, true, 8), (56, true, 6), (57, true, 11), (58, true, 11), (60, true, 11), (61, true, 14), (63, true, 22), (64, true, 11), (67, true, 22), (68, true, 11), (71, true, 14), (73, true, 14), (74, true, 14), (76, true, 4), (77, true, 8), (78, true, 2), (79, true, 14), (81, true, 3), (82, true, 8), (84, true, 22), (85, true, 22), (86, true, 22), (87, true, 22), (88, true, 143), (89, false, 129)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse42_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf85 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse42)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 78), (4, true, 72), (5, true, 78), (6, true, 72), (7, true, 78), (8, true, 78), (9, true, 78), (11, true, 26), (12, true, 26), (13, true, 42), (14, true, 42), (15, true, 42), (16, true, 26), (17, true, 26), (18, true, 26), (20, true, 26), (22, true, 36), (23, true, 78), (24, true, 78), (25, true, 78), (26, true, 78), (27, true, 78), (28, true, 78), (30, true, 78), (32, true, 26), (33, true, 42), (34, true, 42), (35, true, 42), (37, true, 26), (38, true, 26), (41, true, 26), (42, true, 26), (43, true, 42), (44, true, 30), (45, true, 12), (46, true, 36), (47, true, 6), (49, true, 26), (50, true, 26), (53, true, 26), (54, true, 26), (57, true, 30), (58, true, 36), (59, true, 36), (60, true, 18), (62, true, 26), (63, true, 78), (64, true, 36), (65, true, 6), (66, true, 6), (67, true, 78), (68, true, 42), (69, true, 6), (70, true, 26), (72, true, 26), (75, true, 26), (77, true, 26), (79, true, 26), (80, true, 3), (82, true, 26), (83, true, 10), (84, true, 78), (85, true, 78), (86, true, 78), (87, true, 78), (88, true, 504), (89, true, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse42_subset r hr


end ProofLab.Erdos1011N41
