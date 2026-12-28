import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse25

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse25)
    (cert := [(0, true, 6), (1, true, 2), (6, true, 4), (7, true, 4), (8, true, 6), (9, true, 2), (11, true, 6), (12, true, 6), (13, true, 4), (14, true, 2), (15, true, 4), (16, true, 6), (17, true, 6), (19, true, 2), (21, true, 4), (23, true, 5), (24, true, 2), (25, true, 5), (26, true, 2), (27, true, 12), (29, true, 12), (31, true, 6), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 12), (39, true, 24), (42, true, 1), (43, true, 6), (44, true, 54), (45, true, 72), (46, true, 1), (47, true, 6), (49, true, 1), (50, true, 6), (51, true, 214), (53, true, 12), (55, true, 12), (56, true, 12), (58, true, 12), (60, true, 12), (62, true, 24), (64, true, 5), (65, true, 2), (66, true, 66), (69, true, 12), (70, true, 4), (71, true, 3), (75, true, 19), (77, true, 7), (78, true, 4), (80, true, 15), (82, true, 12), (83, true, 12), (84, true, 12), (86, true, 24), (87, true, 12), (88, true, 6), (89, true, 6), (90, true, 12), (92, true, 24), (93, true, 12), (96, true, 24), (99, true, 24), (100, true, 24), (104, true, 7), (107, true, 19), (112, true, 2), (113, true, 2), (115, true, 1), (118, true, 5), (119, true, 6), (121, true, 6), (122, true, 6), (124, true, 6), (125, false, 54), (134, true, 72), (135, false, 214), (136, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse25_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse25)
    (cert := [(2, true, 27), (3, true, 3), (4, true, 3), (5, true, 27), (8, true, 30), (10, true, 27), (11, true, 30), (12, true, 30), (14, true, 3), (16, true, 30), (18, true, 3), (20, true, 3), (22, true, 60), (25, true, 30), (26, true, 30), (28, true, 6), (30, true, 6), (32, true, 6), (34, true, 6), (37, true, 6), (38, true, 30), (40, true, 12), (41, true, 24), (42, true, 30), (43, true, 30), (44, true, 264), (47, true, 60), (48, true, 240), (50, true, 60), (52, true, 6), (54, true, 66), (55, true, 6), (57, true, 6), (59, true, 6), (60, true, 6), (61, true, 66), (63, true, 50), (65, true, 10), (67, true, 30), (68, true, 30), (69, true, 6), (71, true, 60), (72, true, 10), (73, true, 40), (74, true, 70), (76, true, 60), (79, true, 120), (81, true, 6), (83, true, 6), (84, true, 6), (85, true, 66), (87, true, 6), (89, true, 6), (91, true, 6), (92, true, 66), (94, true, 6), (95, true, 66), (97, true, 24), (98, true, 30), (99, true, 12), (101, true, 66), (102, true, 40), (103, true, 10), (104, true, 10), (105, true, 70), (106, true, 50), (108, true, 40), (109, true, 20), (110, true, 70), (111, true, 10), (113, true, 30), (114, true, 30), (116, true, 6), (117, true, 24), (120, true, 30), (121, true, 30), (123, true, 27), (124, true, 27), (125, false, 264), (136, true, 60), (137, false, 66), (139, false, 240)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse25_subset r hr


end ProofLab.Erdos1011N41
