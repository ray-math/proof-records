import ProofLab.Erdos1011N41S10A5L5R127J101T7Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t7_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t7_sparse2)
    (cert := [(1, true, 154), (2, true, 154), (3, true, 154), (4, true, 154), (5, true, 154), (6, true, 154), (7, true, 154), (8, true, 28), (9, true, 98), (10, true, 126), (11, true, 99), (12, true, 99), (13, true, 44), (14, true, 55), (15, true, 70), (16, true, 28), (17, true, 28), (18, true, 126), (19, true, 126), (22, true, 126), (24, true, 154), (25, true, 154), (26, true, 1260), (28, true, 126), (31, true, 99), (32, true, 99), (33, true, 99), (35, true, 126), (36, true, 28), (37, true, 98), (38, true, 126), (41, true, 126), (43, true, 99), (44, true, 22), (45, true, 22), (46, true, 55), (47, true, 99), (49, true, 126), (50, true, 14), (51, true, 84), (52, true, 28), (53, true, 126), (56, true, 126), (58, true, 44), (59, true, 154), (61, true, 55), (62, true, 126), (64, true, 154), (65, true, 33), (66, true, 66), (67, true, 11), (69, true, 33), (70, true, 110), (71, true, 55), (72, true, 88), (76, true, 126), (78, true, 126), (79, true, 14), (80, true, 56), (81, true, 56), (82, true, 126), (84, true, 126), (85, true, 22), (86, true, 52), (87, true, 3), (88, true, 154), (89, true, 154), (90, true, 154), (91, true, 154), (92, true, 154), (94, true, 154), (97, false, 44), (99, true, 154), (100, false, 1260)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t7_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t7_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t7_sparse2)
    (cert := [(0, true, 28), (1, true, 28), (2, true, 28), (3, true, 28), (5, true, 28), (6, true, 28), (7, true, 28), (8, true, 12), (10, true, 12), (11, true, 20), (12, true, 20), (13, true, 12), (14, true, 8), (15, true, 12), (18, true, 12), (20, true, 12), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 28), (25, true, 28), (27, true, 28), (29, true, 12), (30, true, 4), (31, true, 16), (32, true, 20), (33, true, 20), (34, true, 12), (36, true, 12), (39, true, 4), (40, true, 8), (42, true, 12), (43, true, 20), (44, true, 4), (45, true, 8), (46, true, 8), (47, true, 20), (48, true, 12), (51, true, 12), (54, true, 4), (55, true, 8), (57, true, 12), (59, true, 28), (60, true, 20), (62, true, 8), (63, true, 4), (64, true, 28), (65, true, 4), (66, true, 16), (67, true, 4), (68, true, 8), (70, true, 16), (71, true, 8), (72, true, 12), (73, true, 12), (74, true, 8), (75, true, 4), (77, true, 12), (79, true, 12), (82, true, 12), (83, true, 12), (85, true, 6), (86, true, 3), (87, true, 5), (89, true, 28), (90, true, 28), (91, true, 28), (92, true, 28), (94, true, 28), (97, false, 12), (99, true, 28), (100, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t7_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
