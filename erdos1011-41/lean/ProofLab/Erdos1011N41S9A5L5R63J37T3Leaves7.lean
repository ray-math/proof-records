import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse7)
    (cert := [(0, true, 78), (1, true, 42), (2, true, 48), (3, true, 126), (5, true, 120), (7, true, 42), (8, true, 120), (9, true, 120), (10, true, 78), (11, true, 250), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 50), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (23, true, 50), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 50), (29, true, 6), (31, true, 30), (32, true, 20), (33, true, 6), (36, true, 50), (37, true, 20), (38, true, 40), (39, true, 120), (40, true, 120), (41, true, 120), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 120), (46, true, 690), (47, true, 126), (48, true, 1860), (50, true, 6), (52, true, 50), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 6), (58, true, 50), (59, true, 6), (61, true, 50), (62, true, 6), (64, true, 50), (66, true, 420), (67, true, 6), (68, true, 6), (69, true, 6), (70, true, 6), (71, true, 50), (72, true, 6), (75, true, 50), (76, true, 6), (78, true, 50), (80, true, 420), (81, true, 6), (82, true, 6), (83, true, 6), (84, true, 6), (86, true, 50), (87, true, 120), (88, true, 120), (90, true, 4), (91, true, 126), (92, true, 50), (93, true, 420), (94, true, 120), (95, true, 120), (96, true, 126), (97, true, 4), (98, true, 6), (99, true, 126), (100, true, 126), (101, true, 118), (104, true, 50), (106, true, 420), (107, true, 6), (109, true, 420), (110, true, 6), (111, true, 25), (113, true, 160), (114, true, 126), (115, true, 126), (116, true, 78), (117, true, 6), (118, false, 6), (120, true, 120), (121, false, 690), (123, false, 6), (124, true, 126), (125, false, 1860)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse7)
    (cert := [(2, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 126), (15, true, 10), (22, true, 6), (23, true, 4), (28, true, 10), (30, true, 10), (34, true, 8), (35, true, 2), (37, true, 144), (45, true, 338), (46, true, 644), (47, true, 8), (49, true, 8), (51, true, 10), (57, true, 330), (58, true, 10), (60, true, 10), (63, true, 10), (65, true, 144), (71, true, 10), (73, true, 8), (74, true, 2), (77, true, 10), (79, true, 144), (85, true, 10), (87, true, 8), (88, true, 8), (89, true, 8), (90, true, 102), (91, true, 8), (92, true, 10), (93, true, 144), (94, true, 8), (95, true, 8), (97, true, 118), (99, true, 8), (100, true, 8), (101, true, 118), (102, true, 8), (103, true, 2), (105, true, 144), (108, true, 144), (112, true, 10), (113, true, 57), (114, true, 8), (116, true, 8), (120, true, 338), (121, false, 644), (124, true, 8), (125, true, 8), (126, false, 330)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
