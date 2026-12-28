import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse23

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse23)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (5, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (12, true, 10), (13, true, 4), (14, true, 5), (16, true, 5), (17, true, 4), (19, true, 4), (22, true, 4), (23, true, 4), (24, true, 4), (26, true, 6), (27, true, 2), (28, true, 6), (30, true, 5), (32, true, 10), (33, true, 5), (35, true, 5), (36, true, 10), (38, true, 10), (39, true, 4), (41, true, 86), (45, true, 4), (47, true, 4), (48, true, 2), (49, true, 2), (51, true, 4), (53, true, 14), (54, true, 5), (55, true, 10), (56, true, 10), (57, true, 2), (58, true, 2), (59, true, 5), (61, true, 5), (62, true, 10), (63, true, 5), (64, true, 5), (65, true, 5), (66, true, 5), (69, true, 6), (70, true, 4), (71, true, 4), (72, true, 4), (73, true, 14), (75, true, 4), (76, true, 4), (78, true, 4), (80, true, 14), (82, true, 4), (84, true, 14), (86, true, 14), (88, true, 14), (89, true, 5), (92, true, 5), (93, true, 10), (94, true, 4), (95, true, 1), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 6), (101, true, 10), (111, false, 10), (113, true, 20), (115, false, 86), (116, true, 6), (117, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse23_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse23)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 7), (3, true, 7), (4, true, 7), (5, true, 14), (6, true, 7), (7, true, 7), (8, true, 14), (9, true, 7), (10, true, 7), (11, true, 7), (12, true, 7), (13, true, 6), (14, true, 7), (15, true, 7), (17, true, 6), (18, true, 2), (20, true, 4), (21, true, 2), (22, true, 4), (23, true, 6), (25, true, 6), (26, true, 6), (27, true, 14), (29, true, 7), (31, true, 24), (32, true, 102), (34, true, 7), (35, true, 7), (36, true, 14), (37, true, 38), (38, true, 14), (40, true, 6), (42, true, 38), (43, true, 24), (44, true, 6), (46, true, 6), (48, true, 6), (50, true, 6), (52, true, 20), (54, true, 7), (58, true, 6), (60, true, 7), (61, true, 14), (62, true, 7), (63, true, 7), (67, true, 7), (68, true, 14), (70, true, 6), (71, true, 6), (72, true, 6), (73, true, 20), (74, true, 6), (76, true, 6), (77, true, 6), (79, true, 20), (81, true, 6), (83, true, 20), (85, true, 20), (87, true, 20), (90, true, 7), (91, true, 14), (92, true, 7), (94, true, 6), (95, true, 1), (96, true, 7), (97, true, 14), (98, true, 14), (99, true, 1), (100, true, 7), (101, true, 14), (102, false, 24), (111, false, 102), (113, true, 66), (115, true, 38), (116, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse23_subset r hr


end ProofLab.Erdos1011N41
