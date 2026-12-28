import ProofLab.Erdos1011N41S10A5L7R501J149T2Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse17)
    (cert := [(49, true, 1), (54, true, 1), (55, true, 1), (113, true, 1), (137, false, 1), (138, true, 1), (139, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse17_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse17)
    (cert := [(0, true, 248), (1, true, 78), (2, true, 90), (3, true, 16), (4, true, 248), (5, true, 246), (6, true, 200), (7, true, 202), (8, true, 202), (9, true, 186), (10, true, 46), (11, true, 46), (12, true, 123), (13, true, 123), (14, true, 2), (15, true, 246), (16, true, 2), (17, true, 46), (18, true, 2), (19, true, 2), (20, true, 46), (21, true, 48), (22, true, 16), (23, true, 16), (24, true, 14), (25, true, 123), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 46), (30, true, 46), (31, true, 46), (32, true, 46), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 46), (43, true, 48), (44, true, 46), (45, true, 48), (46, true, 48), (47, true, 8), (48, true, 40), (50, true, 202), (51, true, 246), (52, true, 200), (53, true, 2), (56, true, 2), (57, true, 1766), (58, true, 2), (59, true, 2), (60, true, 248), (61, true, 46), (62, true, 79), (63, true, 44), (64, true, 46), (65, true, 46), (66, true, 123), (67, true, 46), (68, true, 158), (69, true, 53), (70, true, 158), (71, true, 123), (72, true, 2), (73, true, 123), (74, true, 246), (75, true, 123), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 248), (80, true, 248), (81, true, 184), (82, true, 62), (83, true, 248), (84, true, 200), (85, true, 46), (86, true, 96), (87, true, 152), (88, true, 494), (89, true, 46), (90, true, 48), (91, true, 46), (92, true, 48), (93, true, 46), (94, true, 2), (95, true, 46), (96, true, 48), (97, true, 46), (98, true, 2), (99, true, 2), (100, true, 123), (101, true, 123), (102, true, 170), (103, true, 2), (104, true, 72), (105, true, 125), (106, true, 2), (107, true, 2), (108, true, 2), (109, true, 46), (110, true, 46), (111, true, 46), (112, true, 46), (114, true, 2), (115, true, 2), (116, true, 2), (117, true, 2), (118, true, 2), (119, true, 2), (120, true, 2), (121, true, 2), (122, true, 46), (123, true, 48), (124, true, 46), (125, true, 48), (126, true, 46), (127, true, 2), (128, true, 123), (129, true, 246), (130, true, 246), (131, true, 248), (132, true, 200), (133, true, 46), (134, true, 2), (135, false, 46), (136, false, 46), (137, true, 648), (138, false, 1766)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse17_subset r hr


end ProofLab.Erdos1011N41
