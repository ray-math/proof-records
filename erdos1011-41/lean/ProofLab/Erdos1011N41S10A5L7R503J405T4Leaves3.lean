import ProofLab.Erdos1011N41S10A5L7R503J405T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 4 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 4 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t4_sparse3)
    (cert := [(0, true, 3690), (1, true, 400), (2, true, 3690), (3, true, 3290), (4, true, 3290), (5, true, 1645), (6, true, 1645), (7, true, 400), (8, true, 1645), (9, true, 400), (10, true, 400), (11, true, 400), (12, true, 400), (13, true, 400), (14, true, 400), (15, true, 400), (16, true, 400), (17, true, 400), (18, true, 400), (19, true, 400), (20, true, 400), (21, true, 400), (22, true, 400), (23, true, 400), (24, true, 400), (25, true, 3210), (29, true, 400), (30, true, 400), (31, true, 400), (32, true, 3290), (33, true, 3290), (34, true, 400), (35, true, 400), (36, true, 400), (37, true, 1645), (38, true, 1734), (39, true, 1734), (40, true, 1467), (41, true, 400), (42, true, 1645), (43, true, 400), (44, true, 400), (45, true, 400), (46, true, 1734), (47, true, 1467), (48, true, 1734), (49, true, 400), (50, true, 89), (51, true, 3379), (52, true, 1645), (53, true, 2045), (54, true, 845), (55, true, 2045), (56, true, 3290), (57, true, 400), (58, true, 400), (59, true, 400), (60, true, 400), (61, true, 3210), (62, true, 400), (63, true, 400), (64, true, 400), (65, true, 400), (66, true, 140), (67, true, 260), (68, true, 400), (69, true, 400), (70, true, 170), (71, true, 230), (72, true, 400), (73, true, 400), (74, true, 400), (75, true, 400), (76, true, 400), (77, true, 400), (78, true, 2890), (79, true, 320), (80, true, 400), (81, true, 400), (82, true, 400), (83, true, 400), (84, true, 350), (85, true, 50), (86, true, 400), (87, true, 360), (88, true, 40), (89, true, 400), (90, true, 400), (91, true, 400), (92, true, 400), (93, true, 310), (94, true, 90), (95, true, 3130), (96, true, 80), (97, true, 2890), (98, true, 320), (99, true, 270), (100, true, 130), (101, true, 160), (102, true, 2970), (103, true, 80), (104, true, 90), (105, true, 310), (106, true, 3210), (107, true, 400), (108, true, 400), (109, true, 400), (110, true, 400), (111, true, 400), (112, true, 400), (113, true, 1605), (114, true, 40), (115, true, 3690), (116, true, 3690), (117, true, 3690), (118, true, 3690), (119, true, 480), (120, true, 3690), (121, true, 3690), (122, true, 3690), (123, true, 3290), (124, true, 400), (127, true, 6580)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 4 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 4 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t4_sparse3)
    (cert := [(26, true, 1), (27, true, 1), (28, true, 1), (122, true, 1), (125, false, 1), (126, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
