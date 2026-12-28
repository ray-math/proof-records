import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse32

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf64 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse32)
    (cert := [(0, true, 27), (1, true, 27), (2, true, 27), (4, true, 27), (5, true, 27), (6, true, 27), (8, true, 9), (9, true, 36), (10, true, 36), (11, true, 36), (14, true, 36), (15, true, 36), (17, true, 36), (20, true, 36), (22, true, 36), (23, true, 18), (24, true, 18), (27, true, 9), (28, true, 27), (29, true, 18), (30, true, 36), (32, true, 36), (33, true, 10), (34, true, 26), (35, true, 36), (37, true, 36), (38, true, 36), (39, true, 36), (41, true, 27), (42, true, 9), (45, true, 11), (46, true, 25), (47, true, 5), (48, true, 15), (49, true, 16), (50, true, 27), (51, true, 9), (52, true, 36), (53, true, 36), (54, true, 36), (57, true, 27), (58, true, 9), (60, true, 41), (61, true, 26), (62, true, 5), (63, true, 36), (64, true, 31), (67, true, 41), (69, true, 14), (70, true, 41), (71, true, 5), (72, true, 4), (73, true, 72), (75, true, 36), (77, true, 36), (78, true, 9), (80, true, 27), (83, true, 36), (84, true, 9), (86, true, 27), (87, true, 18), (89, true, 18), (90, true, 18), (92, true, 27), (93, true, 27), (94, true, 27), (95, true, 27), (97, true, 45), (98, false, 9), (100, false, 189), (101, true, 27), (102, false, 261), (103, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse32_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf65 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse32)
    (cert := [(1, true, 27), (2, true, 27), (3, true, 27), (4, true, 27), (5, true, 27), (7, true, 27), (8, true, 9), (9, true, 36), (10, true, 36), (12, true, 36), (13, true, 36), (16, true, 36), (18, true, 36), (19, true, 36), (21, true, 36), (25, true, 9), (26, true, 27), (27, true, 9), (28, true, 27), (30, true, 36), (31, true, 36), (33, true, 5), (34, true, 31), (35, true, 9), (36, true, 27), (37, true, 36), (38, true, 36), (39, true, 36), (40, true, 9), (42, true, 9), (43, true, 18), (44, true, 6), (46, true, 30), (47, true, 25), (49, true, 11), (50, true, 36), (52, true, 36), (53, true, 36), (54, true, 36), (55, true, 27), (56, true, 9), (59, true, 32), (60, true, 35), (61, true, 5), (63, true, 36), (65, true, 16), (66, true, 10), (67, true, 5), (68, true, 41), (69, true, 14), (70, true, 41), (71, true, 9), (74, true, 72), (76, true, 36), (77, true, 36), (79, true, 18), (81, true, 18), (82, true, 36), (84, true, 18), (85, true, 18), (88, true, 27), (89, true, 9), (90, true, 18), (91, true, 27), (93, true, 27), (94, true, 27), (95, true, 27), (97, true, 27), (98, false, 9), (100, false, 261), (101, true, 27), (102, false, 189), (103, true, 18), (104, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse32_subset r hr


end ProofLab.Erdos1011N41
