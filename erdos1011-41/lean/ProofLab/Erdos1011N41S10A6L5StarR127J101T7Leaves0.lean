import ProofLab.Erdos1011N41S10A6L5StarR127J101T7Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t7_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t7_sparse0)
    (cert := [(0, true, 39), (1, true, 39), (2, true, 39), (4, true, 39), (5, true, 39), (6, true, 39), (7, true, 39), (8, true, 13), (10, true, 39), (11, true, 39), (12, true, 39), (13, true, 39), (14, true, 39), (15, true, 10), (17, true, 10), (18, true, 26), (20, true, 13), (21, true, 13), (22, true, 26), (23, true, 10), (24, true, 10), (25, true, 10), (27, true, 10), (29, true, 29), (30, true, 29), (31, true, 4), (32, true, 39), (33, true, 488), (37, true, 10), (38, true, 13), (39, true, 13), (40, true, 26), (41, true, 26), (42, true, 10), (44, true, 10), (46, true, 10), (48, true, 10), (50, true, 62), (51, true, 26), (53, true, 26), (54, true, 26), (56, true, 10), (58, true, 10), (60, true, 10), (62, true, 10), (64, true, 62), (66, true, 39), (68, true, 39), (69, true, 5), (70, true, 5), (71, true, 26), (72, true, 13), (74, true, 39), (75, true, 13), (76, true, 39), (77, true, 26), (78, true, 10), (80, true, 10), (82, true, 9), (83, true, 24), (84, true, 29), (86, true, 10), (88, true, 10), (90, true, 62), (92, true, 10), (94, true, 62), (97, true, 62), (98, true, 10), (99, true, 16), (100, true, 39), (102, true, 39), (103, true, 39), (104, true, 39), (105, true, 39), (109, false, 39), (112, false, 488)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t7_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t7_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t7_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 1), (9, true, 1), (12, true, 3), (13, true, 2), (15, true, 1), (16, true, 1), (19, true, 2), (20, true, 1), (21, true, 1), (22, true, 2), (23, true, 1), (24, true, 1), (26, true, 1), (27, true, 1), (28, true, 2), (29, true, 1), (30, true, 2), (32, true, 3), (34, true, 38), (35, true, 35), (36, true, 1), (38, true, 2), (40, true, 2), (41, true, 2), (42, true, 1), (43, true, 1), (45, true, 1), (47, true, 1), (49, true, 5), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 1), (57, true, 1), (59, true, 1), (61, true, 1), (63, true, 5), (65, true, 1), (66, true, 3), (67, true, 1), (68, true, 1), (69, true, 1), (71, true, 2), (72, true, 1), (73, true, 2), (74, true, 1), (75, true, 1), (76, true, 3), (77, true, 2), (79, true, 1), (81, true, 1), (83, true, 5), (85, true, 1), (87, true, 1), (89, true, 5), (91, true, 1), (93, true, 5), (95, true, 2), (96, true, 3), (98, true, 1), (99, true, 1), (100, true, 3), (101, true, 35), (102, true, 3), (103, true, 3), (104, true, 3), (105, true, 3), (109, false, 3), (111, false, 35), (112, true, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t7_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
