import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse3)
    (cert := [(0, true, 63), (2, true, 21), (3, true, 63), (4, true, 21), (5, true, 60), (6, true, 21), (7, true, 39), (8, true, 60), (9, true, 39), (10, true, 146), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 22), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (23, true, 22), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 22), (29, true, 3), (31, true, 22), (32, true, 3), (33, true, 22), (35, true, 38), (36, true, 60), (37, true, 38), (38, true, 16), (39, true, 38), (40, true, 38), (41, true, 3), (42, true, 3), (43, true, 3), (44, true, 234), (45, true, 1104), (46, true, 3), (50, true, 60), (51, true, 3), (52, true, 22), (53, true, 3), (54, true, 3), (55, true, 3), (56, true, 3), (57, true, 22), (58, true, 3), (59, true, 22), (60, true, 3), (61, true, 22), (62, true, 228), (63, true, 3), (64, true, 3), (65, true, 3), (66, true, 3), (68, true, 22), (69, true, 3), (70, true, 22), (71, true, 3), (72, true, 22), (73, true, 228), (74, true, 3), (75, true, 3), (76, true, 3), (77, true, 3), (78, true, 22), (79, true, 60), (80, true, 60), (82, true, 63), (83, true, 23), (84, true, 22), (85, true, 228), (86, true, 60), (87, true, 60), (88, true, 63), (90, true, 23), (91, true, 3), (92, true, 63), (93, true, 63), (94, true, 63), (95, true, 17), (96, true, 22), (98, true, 228), (100, true, 3), (101, true, 228), (102, true, 3), (103, true, 22), (104, true, 81), (105, true, 63), (106, true, 63), (107, true, 39), (108, true, 3), (109, false, 3), (111, false, 234), (112, false, 1104), (114, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 4), (15, true, 1), (22, true, 1), (28, true, 1), (30, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (38, true, 2), (39, true, 1), (40, true, 2), (44, true, 8), (45, true, 33), (47, true, 2), (48, true, 2), (49, true, 2), (52, true, 1), (57, true, 1), (59, true, 1), (61, true, 1), (62, true, 7), (67, true, 1), (70, true, 1), (72, true, 1), (73, true, 7), (78, true, 1), (79, true, 2), (80, true, 2), (81, true, 2), (84, true, 1), (85, true, 7), (86, true, 2), (87, true, 2), (89, true, 2), (92, true, 2), (93, true, 2), (95, true, 2), (97, true, 1), (98, true, 6), (99, true, 1), (101, true, 7), (103, true, 1), (104, true, 2), (106, true, 2), (111, false, 8), (112, false, 33), (113, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
