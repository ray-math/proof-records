import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse98

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf196 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse98)
    (cert := [(32, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (103, false, 1), (104, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse98_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf197 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse98)
    (cert := [(0, true, 28), (1, true, 38), (2, true, 38), (3, true, 38), (4, true, 38), (5, true, 38), (6, true, 38), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 48), (13, true, 4), (14, true, 6), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 48), (19, true, 38), (20, true, 10), (21, true, 38), (22, true, 38), (23, true, 10), (24, true, 10), (25, true, 48), (26, true, 10), (27, true, 10), (28, true, 48), (29, true, 10), (30, true, 48), (31, true, 48), (33, true, 38), (34, true, 152), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 2), (39, true, 8), (40, true, 18), (41, true, 30), (42, true, 38), (43, true, 10), (44, true, 38), (45, true, 114), (49, true, 10), (50, true, 10), (51, true, 48), (52, true, 10), (53, true, 10), (54, true, 28), (55, true, 2), (56, true, 18), (57, true, 10), (58, true, 48), (59, true, 48), (60, true, 38), (61, true, 2), (62, true, 8), (63, true, 38), (64, true, 38), (65, true, 10), (66, true, 10), (67, true, 12), (68, true, 36), (69, true, 10), (70, true, 10), (71, true, 48), (72, true, 10), (73, true, 48), (74, true, 48), (75, true, 10), (76, true, 76), (77, true, 10), (78, true, 26), (79, true, 22), (80, true, 38), (81, true, 38), (82, true, 38), (83, true, 76), (84, true, 38), (85, true, 10), (86, true, 48), (87, true, 48), (88, true, 10), (89, true, 48), (90, true, 48), (91, true, 48), (92, true, 10), (93, true, 9), (94, true, 38), (95, true, 38), (96, true, 38), (97, true, 38), (98, true, 38), (99, false, 484), (100, true, 38), (101, false, 484), (102, true, 38), (103, true, 190), (104, false, 152)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse98_subset r hr


end ProofLab.Erdos1011N41
