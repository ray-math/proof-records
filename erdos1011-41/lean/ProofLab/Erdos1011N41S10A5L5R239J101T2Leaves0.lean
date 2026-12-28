import ProofLab.Erdos1011N41S10A5L5R239J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 ++ [⟨[(1004, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 ++ [⟨[(1004, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t2_sparse0)
    (cert := [(0, true, 11), (1, true, 6), (2, true, 11), (6, true, 11), (7, true, 5), (9, true, 3), (10, true, 6), (11, true, 5), (12, true, 11), (13, true, 11), (14, true, 11), (15, true, 23), (16, true, 11), (17, true, 10), (19, true, 1), (20, true, 5), (21, true, 1), (23, true, 1), (25, true, 1), (26, true, 1), (27, true, 11), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (33, true, 1), (34, true, 1), (36, true, 11), (37, true, 2), (38, true, 1), (40, true, 5), (41, true, 8), (43, true, 12), (45, true, 115), (47, true, 4), (48, true, 8), (51, true, 1), (52, true, 1), (55, true, 1), (56, true, 1), (58, true, 1), (59, true, 1), (62, true, 13), (63, true, 1), (64, true, 13), (66, true, 11), (67, true, 1), (69, true, 12), (71, true, 1), (72, true, 12), (74, true, 6), (75, true, 11), (76, true, 7), (78, true, 1), (79, true, 1), (80, true, 1), (83, true, 13), (84, true, 1), (85, true, 13), (87, true, 1), (88, true, 1), (91, true, 13), (92, true, 1), (93, true, 13), (96, true, 1), (97, true, 8), (98, true, 5), (99, true, 13), (101, true, 3), (102, true, 10), (103, true, 11), (104, true, 1), (105, true, 12), (107, true, 22), (108, true, 2), (110, true, 11), (111, true, 1), (113, true, 1), (114, true, 5), (115, true, 11), (116, true, 5), (117, true, 5), (118, true, 11), (119, true, 6), (120, true, 11), (121, false, 12), (125, false, 115)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 ++ [⟨[(1004, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 ++ [⟨[(1004, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t2_sparse0)
    (cert := [(0, true, 72), (2, true, 20), (3, true, 58), (4, true, 26), (5, true, 32), (6, true, 78), (7, true, 78), (8, true, 78), (12, true, 78), (13, true, 78), (14, true, 72), (16, true, 72), (17, true, 78), (18, true, 6), (20, true, 46), (22, true, 6), (24, true, 6), (27, true, 78), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 6), (32, true, 6), (35, true, 6), (36, true, 78), (37, true, 6), (39, true, 6), (40, true, 54), (41, true, 30), (42, true, 78), (44, true, 352), (46, true, 78), (48, true, 78), (49, true, 294), (50, true, 6), (53, true, 6), (54, true, 6), (57, true, 6), (58, true, 6), (60, true, 6), (61, true, 84), (63, true, 6), (65, true, 84), (66, true, 78), (68, true, 78), (70, true, 6), (72, true, 32), (73, true, 46), (74, true, 78), (76, true, 78), (77, true, 6), (79, true, 6), (81, true, 6), (82, true, 84), (84, true, 6), (86, true, 84), (87, true, 6), (89, true, 6), (90, true, 84), (92, true, 6), (94, true, 18), (95, true, 66), (96, true, 6), (97, true, 84), (100, true, 84), (101, true, 84), (103, true, 52), (104, true, 26), (105, true, 26), (106, true, 52), (107, true, 104), (109, true, 78), (112, true, 3), (114, true, 36), (115, true, 52), (116, true, 46), (119, true, 32), (120, true, 78), (121, false, 26), (125, true, 78), (129, false, 352), (130, false, 294)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
