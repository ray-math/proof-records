import ProofLab.Erdos1011N41S10A6L5StarR127J101T7Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t7_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t7_sparse2)
    (cert := [(0, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (6, true, 126), (7, true, 126), (8, true, 126), (9, true, 126), (10, true, 14), (11, true, 126), (13, true, 1), (14, true, 1), (15, true, 14), (16, true, 56), (17, true, 70), (19, true, 70), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 22), (26, true, 119), (27, true, 126), (28, true, 126), (30, true, 252), (31, true, 1), (32, true, 70), (33, true, 56), (34, true, 14), (35, true, 70), (40, true, 1), (41, true, 126), (42, true, 126), (43, true, 126), (44, true, 1), (45, true, 1), (46, true, 1), (49, true, 141), (50, true, 70), (51, true, 70), (53, true, 56), (54, true, 14), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 82), (61, true, 59), (62, true, 112), (63, true, 56), (64, true, 42), (65, true, 1), (66, true, 56), (67, true, 112), (68, true, 42), (69, true, 56), (71, true, 126), (72, true, 28), (73, true, 1), (74, true, 1), (75, true, 107), (76, true, 34), (77, true, 1), (78, true, 1), (80, true, 18), (81, true, 123), (83, true, 1), (84, true, 123), (85, true, 18), (86, true, 125), (88, true, 16), (89, true, 1), (90, true, 69), (91, true, 126), (93, true, 126), (94, true, 126), (95, true, 126), (99, false, 126), (101, true, 126), (104, true, 252), (105, true, 378)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t7_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t7_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t7_sparse2)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (25, true, 2), (28, true, 2), (29, true, 2), (32, true, 1), (33, true, 1), (35, true, 1), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (47, true, 1), (48, true, 1), (50, true, 1), (52, true, 1), (53, true, 1), (60, true, 1), (61, true, 1), (63, true, 1), (64, true, 2), (66, true, 2), (67, true, 1), (70, true, 1), (71, true, 2), (75, true, 2), (79, true, 1), (82, true, 1), (84, true, 1), (85, true, 1), (87, true, 2), (90, true, 1), (92, true, 2), (93, true, 2), (95, true, 2), (101, true, 4), (103, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t7_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
