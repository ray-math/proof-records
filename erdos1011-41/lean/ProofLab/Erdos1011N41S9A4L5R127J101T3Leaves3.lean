import ProofLab.Erdos1011N41S9A4L5R127J101T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t3_sparse3)
    (cert := [(0, true, 604), (2, true, 98), (3, true, 14), (4, true, 70), (5, true, 84), (7, true, 196), (8, true, 196), (9, true, 196), (10, true, 492), (11, true, 14), (12, true, 14), (14, true, 110), (15, true, 14), (16, true, 98), (17, true, 98), (18, true, 14), (19, true, 98), (20, true, 14), (22, true, 110), (23, true, 14), (24, true, 14), (25, true, 688), (26, true, 14), (27, true, 578), (28, true, 744), (29, true, 110), (30, true, 56), (34, true, 14), (35, true, 14), (36, true, 14), (37, true, 110), (38, true, 14), (39, true, 110), (40, true, 14), (41, true, 98), (42, true, 98), (43, true, 14), (44, true, 98), (45, true, 14), (46, true, 110), (47, true, 14), (48, true, 14), (49, true, 14), (50, true, 14), (51, true, 14), (53, true, 48), (54, true, 62), (55, true, 14), (56, true, 14), (57, true, 14), (58, true, 14), (60, true, 110), (61, true, 14), (62, true, 38), (63, true, 72), (65, true, 14), (66, true, 98), (67, true, 98), (68, true, 98), (69, true, 110), (70, true, 154), (71, true, 98), (72, true, 42), (73, true, 14), (74, true, 196), (76, true, 112), (77, true, 112), (78, true, 70), (79, true, 196), (82, true, 110), (84, true, 14), (86, true, 110), (88, true, 14), (89, true, 86), (90, true, 24), (91, true, 14), (94, true, 110), (95, true, 14), (96, true, 110), (98, true, 55), (100, true, 43), (103, true, 702), (104, true, 702), (105, true, 632), (106, true, 508), (107, true, 702), (108, true, 196), (109, true, 14), (110, false, 14), (112, false, 14), (115, true, 688), (116, false, 70), (117, true, 1322)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t3_sparse3)
    (cert := [(0, true, 28), (1, true, 28), (4, true, 28), (6, true, 28), (7, true, 28), (8, true, 28), (13, true, 12), (16, true, 7), (17, true, 7), (19, true, 7), (21, true, 8), (22, true, 4), (25, true, 28), (29, true, 12), (31, true, 28), (32, true, 21), (33, true, 28), (37, true, 12), (39, true, 12), (41, true, 7), (42, true, 7), (44, true, 7), (46, true, 12), (52, true, 4), (53, true, 8), (59, true, 12), (63, true, 8), (64, true, 4), (66, true, 21), (67, true, 14), (69, true, 12), (71, true, 7), (72, true, 28), (75, true, 14), (76, true, 14), (77, true, 21), (80, true, 7), (81, true, 7), (83, true, 12), (85, true, 4), (87, true, 8), (90, true, 12), (92, true, 8), (93, true, 4), (97, true, 12), (99, true, 7), (101, true, 5), (102, true, 2), (103, true, 28), (104, true, 16), (106, true, 28), (107, true, 28), (108, true, 28), (115, true, 28), (116, true, 77)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
