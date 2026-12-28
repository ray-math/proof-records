import ProofLab.Erdos1011N41S10A6L5StarR127J101T7Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t7_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t7_sparse6)
    (cert := [(0, true, 1259), (1, true, 117), (2, true, 117), (3, true, 117), (5, true, 117), (6, true, 117), (7, true, 117), (10, true, 117), (11, true, 117), (12, true, 117), (13, true, 13), (14, true, 92), (15, true, 25), (16, true, 117), (19, true, 25), (21, true, 25), (24, true, 65), (25, true, 52), (26, true, 13), (27, true, 13), (28, true, 52), (29, true, 25), (32, true, 25), (34, true, 25), (37, true, 25), (38, true, 42), (39, true, 92), (40, true, 21), (44, true, 1259), (45, true, 1259), (46, true, 1142), (51, true, 25), (53, true, 65), (54, true, 65), (56, true, 65), (59, true, 25), (61, true, 25), (63, true, 25), (65, true, 25), (67, true, 155), (69, true, 65), (71, true, 65), (73, true, 65), (75, true, 25), (77, true, 25), (79, true, 25), (81, true, 25), (82, true, 155), (84, true, 117), (85, true, 52), (86, true, 26), (89, true, 25), (90, true, 52), (92, true, 26), (93, true, 117), (94, true, 39), (96, true, 117), (97, true, 13), (98, true, 26), (101, true, 25), (102, true, 25), (104, true, 155), (106, true, 25), (108, true, 25), (110, true, 155), (112, true, 25), (113, true, 155), (115, true, 21), (116, true, 92), (117, true, 42), (118, true, 25), (119, true, 40), (120, true, 1142), (121, true, 117), (122, true, 1259), (124, true, 117), (125, true, 2518), (127, false, 1142)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t7_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t7_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t7_sparse6)
    (cert := [(0, true, 117), (2, true, 117), (4, true, 117), (8, true, 117), (9, true, 117), (10, true, 117), (11, true, 117), (12, true, 117), (13, true, 13), (15, true, 117), (17, true, 117), (18, true, 117), (20, true, 34), (22, true, 34), (23, true, 65), (25, true, 65), (28, true, 65), (30, true, 15), (31, true, 19), (33, true, 34), (35, true, 34), (36, true, 34), (40, true, 36), (41, true, 30), (42, true, 15), (43, true, 83), (47, true, 117), (48, true, 117), (49, true, 117), (50, true, 1511), (52, true, 34), (53, true, 65), (54, true, 13), (55, true, 52), (57, true, 52), (58, true, 13), (60, true, 34), (62, true, 34), (64, true, 34), (66, true, 34), (68, true, 164), (70, true, 65), (72, true, 65), (74, true, 65), (76, true, 34), (78, true, 34), (80, true, 34), (81, true, 34), (83, true, 164), (84, true, 52), (85, true, 117), (87, true, 26), (88, true, 34), (90, true, 104), (91, true, 52), (93, true, 39), (94, true, 117), (95, true, 52), (98, true, 13), (99, true, 13), (100, true, 34), (102, true, 34), (103, true, 117), (105, true, 47), (107, true, 34), (109, true, 34), (111, true, 164), (112, true, 34), (114, true, 164), (117, true, 164), (118, true, 34), (119, true, 31), (121, true, 117), (122, true, 117), (123, true, 117), (124, true, 117), (127, true, 351), (128, false, 1511)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t7_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
