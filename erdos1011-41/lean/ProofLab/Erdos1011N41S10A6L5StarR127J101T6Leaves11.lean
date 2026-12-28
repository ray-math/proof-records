import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse11)
    (cert := [(0, true, 14), (3, true, 14), (5, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (11, true, 14), (12, true, 14), (15, true, 14), (17, true, 14), (18, true, 14), (19, true, 6), (20, true, 4), (23, true, 10), (24, true, 7), (27, true, 7), (29, true, 7), (31, true, 6), (32, true, 4), (35, true, 6), (37, true, 4), (38, true, 8), (39, true, 2), (41, true, 10), (44, true, 14), (45, true, 10), (46, true, 46), (47, true, 14), (48, true, 60), (49, true, 262), (52, true, 10), (53, true, 7), (55, true, 7), (57, true, 7), (59, true, 10), (61, true, 10), (63, true, 10), (65, true, 10), (67, true, 24), (69, true, 7), (70, true, 7), (73, true, 7), (74, true, 10), (76, true, 10), (79, true, 10), (81, true, 10), (83, true, 24), (84, true, 14), (85, true, 7), (86, true, 10), (87, true, 7), (88, true, 14), (91, true, 7), (92, true, 14), (95, true, 10), (97, true, 10), (98, true, 4), (99, true, 20), (102, true, 10), (104, true, 10), (106, true, 24), (108, true, 10), (110, true, 24), (112, true, 24), (115, true, 3), (116, true, 4), (117, true, 14), (118, true, 14), (119, true, 46), (120, true, 14), (121, true, 14), (122, false, 46), (125, true, 74), (126, false, 262)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse11)
    (cert := [(0, true, 78), (1, true, 78), (2, true, 78), (3, true, 78), (4, true, 78), (6, true, 78), (9, true, 78), (10, true, 78), (11, true, 78), (12, true, 78), (13, true, 52), (14, true, 78), (16, true, 78), (21, true, 88), (22, true, 10), (23, true, 78), (24, true, 78), (25, true, 26), (26, true, 78), (28, true, 26), (29, true, 78), (30, true, 26), (33, true, 88), (34, true, 48), (36, true, 40), (40, true, 88), (41, true, 38), (42, true, 50), (43, true, 218), (46, true, 2048), (47, true, 78), (48, true, 3140), (50, true, 78), (51, true, 88), (54, true, 104), (56, true, 104), (57, true, 104), (58, true, 1014), (59, true, 88), (60, true, 88), (62, true, 88), (64, true, 88), (66, true, 218), (68, true, 78), (69, true, 26), (70, true, 78), (71, true, 26), (72, true, 78), (73, true, 26), (74, true, 88), (75, true, 88), (77, true, 10), (78, true, 78), (80, true, 88), (82, true, 218), (85, true, 234), (86, true, 88), (89, true, 234), (90, true, 78), (93, true, 234), (94, true, 78), (96, true, 88), (97, true, 88), (99, true, 218), (100, true, 30), (101, true, 58), (103, true, 88), (105, true, 218), (107, true, 88), (109, true, 218), (111, true, 218), (113, true, 23), (114, true, 16), (116, true, 26), (119, true, 2126), (120, true, 78), (121, true, 78), (122, false, 2048), (125, true, 3218), (126, true, 78), (127, false, 1014)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
