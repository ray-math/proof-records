import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse37

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf74 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse37)
    (cert := [(0, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 2), (11, true, 18), (12, true, 18), (13, true, 2), (14, true, 11), (16, true, 11), (18, true, 11), (19, true, 20), (24, true, 20), (26, true, 2), (27, true, 18), (29, true, 4), (30, true, 4), (31, true, 12), (33, true, 178), (36, true, 22), (37, true, 22), (38, true, 22), (39, true, 20), (41, true, 11), (42, true, 11), (45, true, 11), (46, true, 20), (48, true, 20), (51, true, 20), (53, true, 2), (54, true, 16), (55, true, 2), (56, true, 11), (57, true, 11), (59, true, 11), (60, true, 20), (62, true, 20), (64, true, 20), (69, true, 20), (70, true, 11), (71, true, 11), (72, true, 11), (74, true, 20), (76, true, 11), (78, true, 22), (82, true, 11), (83, true, 22), (85, true, 20), (87, true, 20), (88, true, 20), (91, true, 20), (93, true, 10), (94, true, 6), (95, true, 4), (98, true, 9), (99, true, 2), (100, true, 22), (101, true, 22), (104, true, 22), (105, true, 22), (107, true, 66), (108, false, 178), (109, true, 22), (110, true, 22), (111, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse37_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf75 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse37)
    (cert := [(1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 20), (13, true, 20), (14, true, 22), (15, true, 22), (17, true, 22), (20, true, 6), (21, true, 4), (22, true, 10), (23, true, 20), (25, true, 18), (26, true, 2), (28, true, 2), (29, true, 16), (32, true, 2), (34, true, 22), (35, true, 178), (36, true, 22), (37, true, 22), (38, true, 88), (40, true, 20), (41, true, 22), (43, true, 22), (44, true, 66), (47, true, 20), (49, true, 20), (50, true, 4), (52, true, 16), (53, true, 20), (56, true, 22), (58, true, 22), (59, true, 22), (61, true, 20), (63, true, 20), (65, true, 12), (66, true, 2), (67, true, 6), (68, true, 20), (73, true, 44), (75, true, 20), (77, true, 22), (79, true, 22), (80, true, 22), (81, true, 44), (84, true, 22), (86, true, 20), (87, true, 20), (89, true, 20), (90, true, 20), (92, true, 18), (95, true, 2), (96, true, 9), (97, true, 2), (102, true, 22), (103, true, 22), (104, true, 22), (105, true, 22), (107, true, 132), (108, true, 22), (109, false, 178), (110, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse37_subset r hr


end ProofLab.Erdos1011N41
