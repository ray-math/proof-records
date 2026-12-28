import ProofLab.Erdos1011N41S10A5L7R255J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t3_sparse0)
    (cert := [(0, true, 280), (1, true, 40), (2, true, 80), (5, true, 240), (6, true, 100), (7, true, 60), (9, true, 60), (10, true, 40), (11, true, 60), (12, true, 280), (13, true, 200), (16, true, 280), (18, true, 260), (19, true, 200), (20, true, 650), (21, true, 20), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 20), (26, true, 20), (27, true, 20), (28, true, 20), (29, true, 20), (30, true, 20), (31, true, 20), (32, true, 20), (33, true, 20), (34, true, 20), (35, true, 20), (36, true, 20), (37, true, 20), (38, true, 260), (39, true, 260), (40, true, 260), (41, true, 130), (42, true, 20), (43, true, 20), (44, true, 20), (45, true, 20), (46, true, 20), (47, true, 20), (48, true, 20), (49, true, 20), (50, true, 20), (51, true, 20), (52, true, 20), (53, true, 20), (54, true, 3380), (57, true, 20), (58, true, 20), (59, true, 20), (60, true, 20), (61, true, 20), (62, true, 20), (63, true, 20), (64, true, 20), (65, true, 20), (66, true, 20), (67, true, 20), (68, true, 20), (69, true, 910), (71, true, 20), (72, true, 20), (73, true, 20), (74, true, 20), (75, true, 20), (76, true, 20), (77, true, 20), (78, true, 20), (79, true, 20), (80, true, 20), (81, true, 20), (82, true, 20), (83, true, 386), (84, true, 386), (85, true, 138), (86, true, 455), (87, true, 455), (89, true, 20), (90, true, 73), (91, true, 73), (92, true, 20), (93, true, 910), (95, true, 260), (96, true, 260), (97, true, 390), (98, true, 20), (101, true, 20), (102, true, 20), (105, true, 20), (106, true, 455), (107, true, 455), (109, true, 53), (110, true, 53), (111, true, 122), (112, true, 122), (113, true, 20), (114, true, 20), (115, true, 910), (117, true, 20), (118, true, 20), (119, true, 20), (120, true, 910), (124, true, 20), (125, true, 260), (126, true, 260), (127, true, 130), (128, true, 260), (129, true, 20), (130, true, 20), (131, true, 20), (132, true, 20), (133, true, 20), (134, true, 20), (135, true, 20), (136, true, 455), (137, true, 280), (138, true, 280), (139, true, 280), (140, true, 280), (141, true, 260), (142, true, 20), (143, false, 3380)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t3_sparse0)
    (cert := [(2, true, 10), (3, true, 10), (4, true, 10), (7, true, 10), (8, true, 10), (14, true, 10), (15, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 20), (38, true, 10), (39, true, 10), (40, true, 10), (55, true, 10), (56, true, 110), (70, true, 30), (83, true, 15), (84, true, 15), (86, true, 12), (87, true, 12), (88, true, 6), (90, true, 1), (91, true, 1), (94, true, 30), (95, true, 15), (96, true, 15), (99, true, 4), (100, true, 4), (103, true, 1), (104, true, 1), (106, true, 10), (107, true, 10), (108, true, 10), (116, true, 30), (121, true, 10), (122, true, 10), (123, true, 10), (125, true, 30), (136, true, 15), (137, true, 10), (140, true, 10), (141, true, 10), (143, true, 10), (144, false, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
