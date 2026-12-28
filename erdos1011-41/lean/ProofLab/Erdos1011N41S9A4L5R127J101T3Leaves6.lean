import ProofLab.Erdos1011N41S9A4L5R127J101T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t3_sparse6)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (4, true, 4), (5, true, 22), (6, true, 4), (7, true, 4), (8, true, 4), (11, true, 3), (20, true, 3), (23, true, 18), (24, true, 22), (25, true, 22), (26, true, 18), (31, true, 3), (37, true, 3), (40, true, 3), (47, true, 4), (48, true, 4), (49, true, 4), (51, true, 3), (57, true, 1), (58, true, 2), (64, true, 3), (66, true, 1), (67, true, 2), (69, true, 4), (73, true, 3), (75, true, 4), (81, true, 4), (83, true, 1), (84, true, 2), (86, true, 3), (90, true, 2), (91, true, 1), (93, true, 3), (96, true, 3), (99, true, 1), (100, true, 1), (102, true, 4), (103, true, 22), (105, true, 1), (106, true, 4), (109, true, 62), (111, false, 18), (112, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t3_sparse6)
    (cert := [(0, true, 152), (1, true, 16), (3, true, 8), (5, true, 136), (7, true, 56), (8, true, 136), (9, true, 16), (10, true, 16), (11, true, 83), (12, true, 8), (13, true, 8), (14, true, 48), (15, true, 68), (16, true, 16), (17, true, 68), (18, true, 16), (19, true, 83), (21, true, 16), (22, true, 16), (25, true, 136), (27, true, 136), (28, true, 80), (29, true, 394), (30, true, 16), (32, true, 83), (33, true, 16), (34, true, 16), (35, true, 16), (36, true, 16), (38, true, 83), (39, true, 16), (41, true, 83), (42, true, 16), (43, true, 68), (44, true, 68), (45, true, 16), (46, true, 68), (50, true, 16), (51, true, 83), (52, true, 16), (53, true, 16), (54, true, 16), (55, true, 16), (56, true, 16), (58, true, 83), (59, true, 16), (60, true, 16), (61, true, 16), (62, true, 16), (63, true, 23), (64, true, 60), (65, true, 16), (66, true, 46), (67, true, 37), (68, true, 16), (69, true, 88), (70, true, 68), (71, true, 48), (72, true, 83), (74, true, 68), (75, true, 68), (76, true, 68), (77, true, 16), (78, true, 136), (79, true, 84), (80, true, 84), (81, true, 36), (82, true, 136), (83, true, 53), (84, true, 30), (85, true, 16), (87, true, 53), (88, true, 30), (89, true, 16), (91, true, 83), (92, true, 16), (94, true, 83), (95, true, 16), (96, true, 83), (97, true, 15), (98, true, 53), (101, true, 152), (102, true, 152), (103, true, 152), (104, true, 152), (105, true, 69), (106, true, 128), (107, true, 16), (108, false, 16), (109, true, 136), (110, false, 16), (111, true, 216), (112, false, 394)])
    (bcert := [(230, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
