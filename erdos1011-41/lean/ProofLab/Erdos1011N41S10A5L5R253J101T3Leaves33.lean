import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse33

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf66 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse33)
    (cert := [(0, true, 9), (1, true, 7), (2, true, 5), (3, true, 7), (5, true, 5), (6, true, 7), (7, true, 14), (9, true, 14), (10, true, 14), (11, true, 14), (13, true, 14), (15, true, 2), (17, true, 7), (18, true, 7), (20, true, 2), (22, true, 2), (24, true, 2), (27, true, 2), (28, true, 2), (29, true, 8), (30, true, 8), (33, true, 7), (34, true, 62), (35, true, 12), (37, true, 7), (38, true, 7), (39, true, 14), (40, true, 14), (41, true, 14), (42, true, 2), (46, true, 14), (47, true, 2), (48, true, 2), (49, true, 2), (51, true, 2), (53, true, 16), (55, true, 7), (56, true, 2), (57, true, 7), (58, true, 7), (59, true, 7), (60, true, 7), (61, true, 7), (62, true, 7), (63, true, 14), (64, true, 2), (65, true, 2), (66, true, 2), (68, true, 16), (69, true, 2), (70, true, 2), (71, true, 2), (73, true, 16), (74, true, 2), (76, true, 16), (77, true, 12), (78, true, 4), (81, true, 8), (82, true, 8), (84, true, 7), (85, true, 14), (86, true, 7), (87, true, 2), (88, true, 5), (89, true, 14), (90, true, 14), (91, true, 14), (92, true, 14), (94, true, 14), (95, false, 62), (104, true, 12), (106, true, 42), (108, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse33_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf67 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse33)
    (cert := [(1, true, 15), (2, true, 60), (4, true, 45), (5, true, 60), (7, true, 60), (8, true, 60), (10, true, 60), (12, true, 60), (14, true, 15), (16, true, 11), (17, true, 30), (19, true, 30), (21, true, 11), (23, true, 11), (25, true, 5), (26, true, 6), (27, true, 11), (28, true, 11), (29, true, 60), (31, true, 11), (32, true, 30), (34, true, 290), (35, true, 60), (36, true, 30), (38, true, 30), (39, true, 60), (40, true, 30), (42, true, 11), (43, true, 60), (44, true, 60), (45, true, 60), (47, true, 11), (48, true, 11), (50, true, 11), (52, true, 11), (53, true, 71), (54, true, 15), (55, true, 15), (56, true, 11), (57, true, 30), (58, true, 60), (59, true, 30), (61, true, 30), (62, true, 60), (63, true, 30), (64, true, 11), (65, true, 11), (67, true, 11), (68, true, 71), (69, true, 11), (70, true, 11), (72, true, 11), (73, true, 71), (75, true, 11), (76, true, 71), (77, true, 60), (78, true, 6), (79, true, 5), (80, true, 49), (83, true, 22), (84, true, 30), (85, true, 45), (86, true, 45), (87, true, 11), (88, true, 19), (89, true, 60), (90, true, 15), (91, true, 60), (92, true, 49), (93, true, 60), (94, true, 60), (95, false, 290), (104, true, 60), (106, true, 90), (107, true, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse33_subset r hr


end ProofLab.Erdos1011N41
