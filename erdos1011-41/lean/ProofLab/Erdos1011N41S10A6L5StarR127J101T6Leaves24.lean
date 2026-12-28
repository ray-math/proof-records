import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse24

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse24)
    (cert := [(0, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (14, true, 8), (17, true, 9), (19, true, 2), (20, true, 7), (22, true, 9), (31, true, 8), (32, true, 8), (33, true, 16), (38, true, 16), (39, true, 16), (40, true, 16), (42, true, 9), (44, true, 9), (46, true, 9), (47, true, 16), (48, true, 16), (49, true, 16), (54, true, 16), (57, true, 1), (58, true, 8), (59, true, 9), (60, true, 2), (61, true, 7), (66, true, 16), (67, true, 5), (68, true, 16), (69, true, 4), (72, true, 5), (73, true, 12), (75, true, 8), (76, true, 2), (77, true, 7), (78, true, 14), (80, true, 4), (82, true, 2), (86, true, 16), (89, true, 16), (93, true, 8), (94, true, 8), (95, true, 16), (98, true, 1), (100, true, 7), (101, true, 16), (102, true, 16), (104, true, 16), (105, true, 16), (106, true, 16), (108, true, 48), (110, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse24_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse24)
    (cert := [(0, true, 1142), (1, true, 117), (2, true, 117), (3, true, 117), (5, true, 117), (6, true, 117), (8, true, 117), (10, true, 117), (11, true, 13), (12, true, 92), (13, true, 25), (14, true, 117), (15, true, 25), (16, true, 25), (18, true, 65), (20, true, 52), (21, true, 13), (22, true, 13), (23, true, 52), (24, true, 25), (25, true, 25), (26, true, 25), (27, true, 25), (28, true, 42), (29, true, 92), (30, true, 21), (33, true, 1142), (34, true, 1142), (35, true, 1025), (36, true, 117), (37, true, 117), (41, true, 25), (43, true, 65), (44, true, 65), (45, true, 65), (50, true, 25), (51, true, 25), (52, true, 25), (53, true, 25), (55, true, 155), (56, true, 65), (59, true, 65), (60, true, 65), (62, true, 25), (63, true, 25), (64, true, 25), (65, true, 25), (66, true, 155), (67, true, 117), (68, true, 52), (70, true, 26), (71, true, 25), (72, true, 52), (74, true, 26), (75, true, 117), (77, true, 39), (79, true, 117), (80, true, 13), (81, true, 26), (83, true, 25), (84, true, 25), (85, true, 155), (87, true, 25), (88, true, 25), (90, true, 155), (91, true, 25), (92, true, 155), (95, true, 21), (96, true, 92), (97, true, 42), (99, true, 25), (100, true, 40), (101, true, 1142), (102, true, 117), (103, true, 1142), (105, true, 117), (106, true, 2284), (107, true, 234), (108, false, 1025)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse24_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
