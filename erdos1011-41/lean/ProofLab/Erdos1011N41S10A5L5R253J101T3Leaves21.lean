import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse21)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 4), (4, true, 2), (5, true, 2), (6, true, 6), (7, true, 4), (9, true, 6), (10, true, 6), (11, true, 2), (14, true, 6), (16, true, 10), (17, true, 6), (18, true, 4), (19, true, 6), (21, true, 3), (22, true, 6), (23, true, 3), (25, true, 6), (26, true, 16), (27, true, 6), (28, true, 4), (29, true, 6), (30, true, 16), (31, true, 6), (32, true, 10), (33, true, 16), (34, true, 2), (35, true, 30), (36, true, 3), (37, true, 6), (38, true, 58), (39, true, 218), (40, true, 3), (41, true, 6), (42, true, 3), (43, true, 6), (44, true, 6), (45, true, 104), (46, true, 16), (47, true, 90), (48, true, 16), (49, true, 16), (50, true, 16), (51, true, 16), (52, true, 32), (55, true, 3), (56, true, 6), (57, true, 16), (59, true, 9), (63, true, 25), (65, true, 9), (70, true, 25), (71, true, 98), (73, true, 16), (74, true, 16), (75, true, 16), (77, true, 32), (78, true, 16), (79, true, 16), (80, true, 16), (81, true, 32), (83, true, 16), (84, true, 32), (86, true, 32), (87, true, 32), (90, true, 9), (92, true, 25), (94, true, 2), (95, true, 2), (97, true, 1), (99, true, 7), (101, true, 6), (102, true, 2), (105, true, 4), (106, false, 58), (115, false, 218), (117, true, 110), (119, false, 90), (120, false, 98)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse21_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse21)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (6, true, 10), (8, true, 10), (9, true, 5), (10, true, 10), (11, true, 5), (12, true, 5), (13, true, 5), (15, true, 10), (20, true, 10), (24, true, 10), (34, true, 10), (37, true, 10), (40, true, 10), (42, true, 10), (44, true, 10), (45, true, 10), (47, true, 20), (53, true, 10), (54, true, 70), (56, true, 10), (58, true, 10), (60, true, 2), (61, true, 2), (62, true, 10), (63, true, 6), (64, true, 10), (66, true, 2), (67, true, 2), (68, true, 12), (69, true, 2), (70, true, 6), (72, true, 10), (76, true, 10), (82, true, 10), (84, true, 10), (85, true, 10), (88, true, 10), (89, true, 10), (91, true, 20), (93, true, 10), (96, true, 10), (98, true, 5), (100, true, 10), (101, true, 10), (102, true, 10), (103, true, 10), (104, true, 10), (117, true, 20), (119, false, 20), (120, true, 10), (122, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse21_subset r hr


end ProofLab.Erdos1011N41
