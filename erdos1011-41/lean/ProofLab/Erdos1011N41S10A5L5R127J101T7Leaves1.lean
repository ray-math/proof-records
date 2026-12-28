import ProofLab.Erdos1011N41S10A5L5R127J101T7Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t7_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t7_sparse1)
    (cert := [(2, true, 22), (3, true, 22), (4, true, 22), (5, true, 11), (6, true, 22), (7, true, 22), (12, true, 22), (14, true, 22), (15, true, 22), (16, true, 14), (18, true, 14), (20, true, 11), (21, true, 11), (24, true, 11), (27, true, 2), (29, true, 12), (31, true, 6), (32, true, 8), (36, true, 14), (37, true, 10), (38, true, 4), (40, true, 11), (41, true, 22), (42, true, 22), (43, true, 22), (44, true, 22), (45, true, 22), (46, true, 22), (47, true, 129), (50, true, 14), (52, true, 11), (54, true, 11), (56, true, 11), (57, true, 14), (59, true, 14), (62, true, 14), (65, true, 12), (66, true, 2), (67, true, 11), (70, true, 11), (72, true, 11), (73, true, 14), (75, true, 14), (78, true, 14), (80, true, 4), (82, true, 10), (83, true, 22), (86, true, 11), (87, true, 14), (90, true, 22), (91, true, 11), (97, true, 22), (98, true, 11), (99, true, 14), (103, true, 14), (104, true, 14), (106, true, 8), (107, true, 6), (110, true, 14), (112, true, 7), (113, true, 4), (116, true, 22), (117, true, 22), (118, true, 22), (121, false, 129), (122, true, 143)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t7_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t7_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t7_sparse1)
    (cert := [(0, true, 308), (1, true, 308), (8, true, 308), (9, true, 308), (10, true, 308), (11, true, 308), (13, true, 308), (14, true, 308), (15, true, 308), (17, true, 280), (18, true, 280), (19, true, 176), (22, true, 132), (23, true, 44), (25, true, 132), (26, true, 44), (28, true, 252), (30, true, 28), (33, true, 252), (34, true, 28), (35, true, 280), (37, true, 56), (39, true, 224), (48, true, 308), (49, true, 3108), (51, true, 280), (53, true, 176), (54, true, 44), (55, true, 132), (56, true, 176), (58, true, 280), (60, true, 280), (61, true, 28), (63, true, 252), (64, true, 280), (68, true, 176), (69, true, 176), (71, true, 176), (74, true, 280), (76, true, 280), (77, true, 56), (79, true, 224), (81, true, 280), (83, true, 132), (84, true, 308), (85, true, 44), (88, true, 280), (89, true, 264), (92, true, 132), (93, true, 88), (94, true, 44), (95, true, 308), (96, true, 132), (98, true, 44), (100, true, 84), (101, true, 112), (102, true, 84), (103, true, 280), (105, true, 280), (106, true, 280), (108, true, 196), (109, true, 28), (110, true, 56), (111, true, 22), (112, true, 129), (113, true, 3), (114, true, 308), (115, true, 308), (118, true, 308), (119, true, 308), (121, true, 308), (124, false, 44), (126, false, 3108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t7_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
