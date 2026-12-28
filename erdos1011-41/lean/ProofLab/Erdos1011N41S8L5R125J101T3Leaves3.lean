import ProofLab.Erdos1011N41S8L5R125J101T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse3)
    (cert := [(0, true, 8), (1, true, 4), (2, true, 4), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (13, true, 2), (16, true, 40), (17, true, 2), (18, true, 2), (19, true, 10), (21, true, 4), (23, true, 10), (24, true, 4), (27, true, 40), (30, true, 4), (31, true, 2), (32, true, 4), (33, true, 10), (34, true, 10), (35, true, 10), (37, true, 2), (39, true, 6), (41, true, 2), (42, true, 102), (44, true, 4), (45, true, 2), (46, true, 4), (47, true, 10), (49, true, 10), (50, true, 10), (51, true, 2), (52, true, 6), (53, true, 2), (54, true, 2), (55, true, 6), (56, true, 4), (57, true, 6), (58, true, 10), (59, true, 12), (60, true, 12), (61, true, 2), (62, true, 8), (63, true, 4), (65, true, 1), (66, true, 12), (67, true, 12), (68, true, 10), (69, true, 10), (70, true, 12), (74, true, 6), (75, true, 2), (76, true, 10), (77, true, 4), (78, true, 2), (79, true, 2), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 2), (84, true, 6), (85, true, 2), (86, true, 4), (87, true, 2), (88, true, 2), (89, true, 10), (90, true, 10), (91, true, 10), (92, true, 2), (93, true, 6), (94, true, 2), (95, true, 4), (96, true, 2), (97, true, 2), (98, true, 10), (99, true, 10), (100, true, 10), (101, true, 2), (102, true, 6), (103, true, 2), (104, true, 6), (105, true, 4), (106, true, 6), (107, true, 2), (108, false, 40), (111, true, 8), (112, false, 102), (113, false, 40)])
    (bcert := [(1126, false, 6), (1134, false, 6), (1142, false, 6), (1158, false, 6), (1190, false, 6), (1222, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse3)
    (cert := [(0, true, 1), (3, true, 3), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 3), (13, true, 2), (14, true, 1), (15, true, 1), (16, true, 4), (17, true, 1), (18, true, 2), (20, true, 2), (22, true, 2), (23, true, 2), (25, true, 4), (26, true, 1), (28, true, 2), (29, true, 1), (32, true, 3), (34, true, 1), (36, true, 1), (38, true, 1), (40, true, 1), (42, true, 29), (43, true, 1), (46, true, 3), (48, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 3), (55, true, 2), (56, true, 2), (57, true, 5), (59, true, 3), (60, true, 2), (61, true, 1), (62, true, 3), (64, true, 3), (65, true, 1), (66, true, 3), (67, true, 3), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 2), (72, true, 1), (73, true, 1), (108, false, 4), (109, true, 3), (112, false, 29), (113, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
