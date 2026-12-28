import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse31

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf62 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse31)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 9), (4, true, 9), (7, true, 8), (8, true, 9), (10, true, 18), (11, true, 9), (12, true, 9), (13, true, 18), (14, true, 9), (15, true, 9), (17, true, 9), (18, true, 9), (21, true, 1), (22, true, 1), (23, true, 9), (25, true, 9), (27, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (33, true, 2), (34, true, 18), (36, true, 2), (39, true, 9), (40, true, 74), (43, true, 9), (44, true, 9), (46, true, 16), (47, true, 2), (52, true, 18), (53, true, 2), (55, true, 2), (58, true, 2), (59, true, 2), (61, true, 20), (63, true, 9), (64, true, 18), (65, true, 18), (66, true, 18), (67, true, 2), (68, true, 9), (70, true, 9), (71, true, 18), (73, true, 9), (76, true, 9), (77, true, 18), (78, true, 2), (79, true, 2), (81, true, 2), (82, true, 20), (83, true, 2), (84, true, 2), (86, true, 2), (88, true, 20), (89, true, 2), (91, true, 20), (92, true, 14), (93, true, 6), (95, true, 8), (96, true, 12), (98, true, 9), (100, true, 18), (102, true, 9), (103, true, 2), (104, true, 7), (105, true, 8), (106, true, 18), (107, true, 18), (109, true, 9), (110, true, 18), (111, false, 74), (121, true, 16), (124, true, 18), (125, true, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse31_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf63 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse31)
    (cert := [(1, true, 2), (2, true, 3), (3, true, 2), (5, true, 1), (6, true, 2), (9, true, 1), (10, true, 4), (12, true, 4), (14, true, 4), (16, true, 4), (19, true, 2), (20, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (28, true, 2), (30, true, 2), (32, true, 2), (33, true, 2), (35, true, 2), (37, true, 4), (38, true, 2), (40, true, 22), (41, true, 4), (42, true, 2), (45, true, 2), (47, true, 2), (48, true, 4), (49, true, 2), (50, true, 4), (51, true, 27), (54, true, 2), (56, true, 2), (57, true, 2), (60, true, 2), (62, true, 6), (63, true, 2), (67, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (74, true, 2), (75, true, 2), (76, true, 4), (78, true, 2), (79, true, 2), (80, true, 2), (82, true, 6), (83, true, 2), (85, true, 2), (87, true, 2), (88, true, 6), (90, true, 2), (91, true, 6), (93, true, 1), (94, true, 5), (97, true, 6), (99, true, 2), (100, true, 2), (101, true, 4), (103, true, 2), (105, true, 4), (106, true, 3), (107, true, 4), (108, true, 4), (109, true, 4), (110, true, 4), (111, false, 22), (120, true, 4), (123, true, 10), (124, false, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse31_subset r hr


end ProofLab.Erdos1011N41
