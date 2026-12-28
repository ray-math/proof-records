import ProofLab.Erdos1011N41S10A5L5R127J101T6Sparse23

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse23)
    (cert := [(1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 30), (9, true, 12), (10, true, 42), (11, true, 42), (12, true, 16), (14, true, 6), (15, true, 10), (16, true, 27), (17, true, 15), (18, true, 12), (19, true, 27), (21, true, 16), (24, true, 10), (26, true, 6), (28, true, 16), (29, true, 2), (30, true, 14), (32, true, 42), (34, true, 42), (39, true, 16), (41, true, 27), (43, true, 27), (45, true, 27), (47, true, 42), (48, true, 42), (49, true, 42), (50, true, 16), (52, true, 16), (54, true, 10), (57, true, 6), (58, true, 2), (60, true, 14), (61, true, 12), (62, true, 15), (64, true, 9), (65, true, 18), (66, true, 15), (67, true, 12), (69, true, 16), (71, true, 16), (72, true, 16), (76, true, 16), (77, true, 42), (78, true, 3), (79, true, 24), (81, true, 16), (84, true, 21), (85, true, 30), (86, true, 18), (88, true, 12), (89, true, 42), (91, true, 3), (92, true, 24), (93, true, 12), (94, true, 16), (96, true, 6), (98, true, 10), (100, true, 16), (103, true, 10), (104, true, 6), (105, true, 16), (107, true, 1), (108, true, 5), (110, true, 15), (113, true, 42), (114, true, 42), (115, true, 42), (116, true, 42), (118, true, 42), (120, true, 126), (121, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse23_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse23)
    (cert := [(0, true, 154), (4, true, 154), (5, true, 132), (6, true, 154), (7, true, 154), (8, true, 154), (9, true, 22), (10, true, 154), (11, true, 154), (13, true, 140), (14, true, 140), (16, true, 88), (17, true, 88), (19, true, 88), (20, true, 112), (22, true, 14), (23, true, 14), (24, true, 14), (25, true, 42), (26, true, 14), (27, true, 70), (28, true, 140), (31, true, 140), (33, true, 1400), (35, true, 154), (36, true, 154), (37, true, 154), (38, true, 140), (40, true, 66), (42, true, 22), (44, true, 88), (45, true, 44), (46, true, 44), (51, true, 140), (53, true, 140), (54, true, 98), (55, true, 28), (56, true, 14), (59, true, 140), (61, true, 66), (63, true, 22), (64, true, 88), (67, true, 88), (68, true, 140), (70, true, 140), (73, true, 126), (74, true, 14), (75, true, 140), (77, true, 88), (79, true, 22), (80, true, 132), (82, true, 140), (83, true, 66), (84, true, 44), (86, true, 132), (87, true, 22), (89, true, 154), (90, true, 66), (91, true, 22), (93, true, 22), (95, true, 140), (97, true, 140), (99, true, 56), (101, true, 84), (102, true, 140), (106, true, 140), (107, true, 11), (109, true, 63), (110, true, 3), (111, true, 154), (112, true, 154), (115, true, 154), (116, true, 154), (119, true, 462), (120, false, 1400)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse23_subset r hr


end ProofLab.Erdos1011N41
