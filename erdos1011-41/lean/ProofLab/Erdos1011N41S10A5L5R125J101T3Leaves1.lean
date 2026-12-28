import ProofLab.Erdos1011N41S10A5L5R125J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t3_sparse1)
    (cert := [(0, true, 88), (2, true, 88), (4, true, 88), (5, true, 16), (7, true, 88), (8, true, 88), (9, true, 88), (12, true, 6), (13, true, 80), (14, true, 40), (15, true, 40), (16, true, 88), (17, true, 6), (21, true, 82), (22, true, 12), (25, true, 8), (26, true, 24), (27, true, 48), (28, true, 80), (30, true, 8), (32, true, 72), (33, true, 72), (34, true, 8), (35, true, 8), (36, true, 16), (37, true, 8), (38, true, 48), (39, true, 88), (40, true, 968), (44, true, 80), (46, true, 72), (47, true, 22), (49, true, 76), (50, true, 18), (52, true, 80), (53, true, 80), (57, true, 80), (61, true, 80), (63, true, 80), (64, true, 88), (65, true, 6), (66, true, 88), (68, true, 6), (70, true, 80), (71, true, 64), (72, true, 16), (74, true, 80), (76, true, 80), (78, true, 80), (79, true, 80), (80, true, 12), (81, true, 82), (82, true, 66), (83, true, 70), (84, true, 52), (85, true, 88), (87, true, 6), (88, true, 70), (89, true, 88), (90, true, 30), (92, true, 80), (94, true, 80), (97, true, 80), (98, true, 8), (100, true, 72), (101, true, 80), (102, true, 80), (104, true, 80), (105, true, 33), (106, true, 14), (108, true, 88), (109, true, 88), (110, true, 88), (111, true, 88), (112, true, 88), (123, true, 88), (124, false, 968)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t3_sparse1)
    (cert := [(0, true, 16), (1, true, 14), (2, true, 14), (3, true, 2), (4, true, 16), (6, true, 2), (7, true, 16), (8, true, 309), (9, true, 16), (10, true, 3), (11, true, 5), (12, true, 48), (13, true, 6), (15, true, 6), (16, true, 16), (17, true, 16), (18, true, 16), (19, true, 16), (20, true, 16), (22, true, 16), (23, true, 16), (24, true, 16), (25, true, 4), (26, true, 2), (28, true, 3), (29, true, 3), (31, true, 6), (33, true, 6), (35, true, 4), (38, true, 2), (39, true, 16), (41, true, 602), (42, true, 293), (43, true, 293), (45, true, 6), (48, true, 64), (50, true, 64), (51, true, 6), (54, true, 6), (55, true, 1), (56, true, 4), (58, true, 1), (59, true, 4), (60, true, 2), (62, true, 6), (65, true, 64), (67, true, 53), (68, true, 11), (69, true, 6), (71, true, 6), (73, true, 6), (75, true, 6), (77, true, 6), (79, true, 6), (80, true, 51), (81, true, 13), (83, true, 128), (86, true, 64), (88, true, 128), (91, true, 6), (93, true, 6), (95, true, 2), (96, true, 4), (99, true, 6), (101, true, 6), (102, true, 6), (103, true, 6), (106, true, 6), (107, true, 26), (108, true, 16), (109, true, 16), (110, true, 16), (111, true, 16), (112, true, 16), (113, true, 2), (114, false, 293), (115, false, 293), (123, true, 16), (124, true, 602)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
