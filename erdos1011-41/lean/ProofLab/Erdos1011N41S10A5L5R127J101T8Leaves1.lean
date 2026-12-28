import ProofLab.Erdos1011N41S10A5L5R127J101T8Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t8_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 8 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 8 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t8_sparse1)
    (cert := [(0, true, 126), (1, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (8, true, 126), (9, true, 126), (10, true, 28), (12, true, 60), (13, true, 60), (15, true, 77), (16, true, 77), (19, true, 49), (20, true, 28), (21, true, 30), (22, true, 24), (23, true, 6), (25, true, 60), (26, true, 60), (29, true, 60), (33, true, 60), (35, true, 49), (36, true, 28), (38, true, 77), (39, true, 77), (44, true, 36), (45, true, 6), (46, true, 18), (48, true, 60), (49, true, 54), (51, true, 6), (52, true, 60), (54, true, 126), (55, true, 126), (56, true, 126), (58, true, 77), (59, true, 49), (60, true, 28), (61, true, 77), (62, true, 60), (65, true, 42), (67, true, 18), (69, true, 60), (70, true, 60), (72, true, 49), (73, true, 126), (75, true, 56), (78, true, 60), (81, true, 126), (83, true, 21), (84, true, 84), (86, true, 126), (88, true, 49), (89, true, 42), (90, true, 14), (94, true, 12), (95, true, 48), (97, true, 60), (98, true, 12), (100, true, 48), (102, true, 60), (103, true, 54), (104, true, 6), (105, true, 30), (106, true, 47), (107, true, 126), (108, true, 126), (109, true, 126), (110, true, 126), (117, true, 378)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t8_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t8_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 8 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 8 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t8_sparse1)
    (cert := [(2, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 126), (8, true, 126), (9, true, 126), (10, true, 28), (11, true, 60), (14, true, 60), (15, true, 77), (17, true, 77), (18, true, 77), (22, true, 60), (24, true, 60), (27, true, 60), (28, true, 48), (30, true, 6), (31, true, 6), (32, true, 48), (33, true, 12), (34, true, 49), (35, true, 28), (37, true, 77), (39, true, 77), (40, true, 126), (41, true, 126), (42, true, 126), (43, true, 60), (47, true, 60), (50, true, 60), (53, true, 60), (57, true, 77), (59, true, 77), (61, true, 77), (63, true, 60), (64, true, 24), (66, true, 36), (68, true, 60), (71, true, 60), (73, true, 49), (74, true, 98), (75, true, 49), (76, true, 35), (77, true, 6), (78, true, 6), (79, true, 18), (80, true, 30), (81, true, 49), (82, true, 49), (83, true, 126), (85, true, 7), (86, true, 49), (87, true, 49), (88, true, 49), (91, true, 84), (92, true, 42), (93, true, 18), (96, true, 60), (99, true, 60), (101, true, 6), (102, true, 54), (104, true, 60), (105, true, 30), (106, true, 47), (107, true, 126), (108, true, 126), (109, true, 126), (110, true, 126), (116, true, 378)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t8_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
