import ProofLab.Erdos1011N41S10A5L5R125J101T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t3_sparse8)
    (cert := [(0, true, 50), (1, true, 50), (2, true, 40), (3, true, 50), (7, true, 10), (8, true, 40), (9, true, 50), (10, true, 50), (11, true, 50), (12, true, 50), (13, true, 50), (15, true, 10), (18, true, 10), (20, true, 26), (21, true, 24), (23, true, 2), (24, true, 10), (27, true, 10), (29, true, 10), (30, true, 10), (34, true, 10), (36, true, 50), (37, true, 50), (40, true, 50), (41, true, 50), (43, true, 10), (45, true, 10), (46, true, 16), (48, true, 26), (51, true, 10), (53, true, 10), (54, true, 10), (55, true, 10), (59, true, 10), (61, true, 26), (63, true, 26), (67, true, 10), (69, true, 10), (70, true, 10), (72, true, 10), (76, true, 10), (77, true, 10), (80, true, 26), (83, true, 8), (85, true, 50), (86, true, 18), (88, true, 2), (89, true, 24), (92, true, 24), (93, true, 46), (95, true, 6), (97, true, 10), (98, true, 10), (100, true, 10), (103, true, 10), (104, true, 10), (107, true, 10), (109, true, 10), (112, true, 13), (114, true, 10), (115, true, 2), (116, true, 50), (117, true, 50), (118, true, 50), (119, true, 50), (120, true, 50), (121, true, 50), (123, true, 100), (124, true, 50), (125, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t3_sparse8)
    (cert := [(0, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (9, true, 20), (12, true, 20), (13, true, 20), (14, true, 15), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 18), (22, true, 8), (23, true, 10), (24, true, 15), (25, true, 10), (26, true, 5), (28, true, 15), (30, true, 5), (31, true, 5), (32, true, 5), (33, true, 15), (35, true, 150), (38, true, 20), (39, true, 20), (42, true, 15), (44, true, 12), (47, true, 6), (48, true, 16), (49, true, 2), (50, true, 15), (52, true, 15), (54, true, 15), (56, true, 10), (57, true, 5), (58, true, 15), (60, true, 12), (62, true, 6), (64, true, 8), (65, true, 10), (66, true, 15), (68, true, 15), (71, true, 15), (73, true, 10), (74, true, 5), (75, true, 15), (78, true, 15), (79, true, 18), (81, true, 2), (82, true, 2), (84, true, 20), (86, true, 14), (87, true, 4), (90, true, 14), (91, true, 20), (94, true, 18), (96, true, 15), (98, true, 15), (99, true, 15), (101, true, 10), (102, true, 5), (105, true, 15), (106, true, 15), (108, true, 15), (110, true, 3), (111, true, 5), (113, true, 2), (116, true, 20), (117, true, 20), (118, true, 20), (119, true, 20), (120, true, 20), (122, true, 40), (123, false, 150)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
