import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse13)
    (cert := [(1, true, 14), (2, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (8, true, 14), (13, true, 2), (14, true, 2), (15, true, 2), (23, true, 7), (25, true, 2), (26, true, 14), (27, true, 2), (31, true, 10), (33, true, 14), (34, true, 12), (35, true, 14), (43, true, 14), (47, true, 21), (48, true, 14), (49, true, 10), (50, true, 8), (51, true, 8), (53, true, 12), (55, true, 4), (58, true, 4), (60, true, 12), (61, true, 4), (63, true, 4), (68, true, 14), (73, true, 14), (77, true, 7), (78, true, 7), (80, true, 14), (84, true, 2), (85, true, 5), (86, true, 21), (87, true, 21), (88, true, 14), (90, true, 21), (91, true, 14), (93, false, 7), (95, false, 14), (100, true, 14), (102, true, 8), (104, true, 40), (106, true, 45)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse13)
    (cert := [(0, true, 80), (3, true, 55), (4, true, 45), (6, true, 75), (7, true, 75), (8, true, 75), (9, true, 15), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 45), (14, true, 45), (15, true, 45), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (24, true, 5), (25, true, 45), (26, true, 75), (27, true, 45), (28, true, 75), (29, true, 75), (30, true, 140), (32, true, 5), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 5), (41, true, 5), (42, true, 75), (43, true, 15), (44, true, 5), (45, true, 5), (46, true, 5), (50, true, 47), (51, true, 37), (52, true, 51), (53, true, 47), (54, true, 47), (55, true, 41), (56, true, 12), (57, true, 92), (59, true, 10), (61, true, 135), (62, true, 75), (64, true, 15), (65, true, 5), (66, true, 75), (67, true, 15), (69, true, 5), (70, true, 5), (71, true, 5), (72, true, 60), (73, true, 30), (74, true, 5), (75, true, 5), (76, true, 5), (77, true, 30), (79, true, 60), (81, true, 45), (82, true, 45), (83, true, 5), (84, true, 45), (86, true, 80), (87, true, 80), (88, true, 25), (89, true, 35), (90, true, 80), (91, true, 75), (92, true, 5), (95, false, 90), (97, false, 5), (98, false, 5), (100, true, 75), (101, true, 150), (103, false, 185)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
