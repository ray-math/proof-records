import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse11)
    (cert := [(2, true, 12), (3, true, 12), (4, true, 12), (7, true, 12), (8, true, 12), (9, true, 24), (24, true, 1), (25, true, 1), (28, true, 1), (30, true, 12), (32, true, 12), (33, true, 12), (37, true, 12), (39, true, 12), (40, true, 12), (41, true, 12), (42, true, 12), (43, true, 132), (50, true, 1), (51, true, 1), (54, true, 1), (58, true, 36), (63, true, 1), (66, true, 1), (69, true, 1), (72, true, 36), (77, true, 12), (78, true, 11), (80, true, 2), (81, true, 12), (82, true, 12), (83, true, 12), (84, true, 12), (85, true, 11), (86, true, 12), (87, true, 10), (88, true, 4), (92, true, 11), (93, true, 11), (95, true, 4), (96, true, 11), (101, true, 36), (105, true, 36), (109, true, 1), (110, true, 17), (111, true, 12), (113, true, 12), (117, true, 12), (118, true, 12), (120, false, 132), (121, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse11)
    (cert := [(0, true, 390), (1, true, 125), (2, true, 390), (3, true, 780), (5, true, 625), (6, true, 210), (7, true, 750), (8, true, 540), (10, true, 30), (11, true, 30), (12, true, 30), (13, true, 30), (14, true, 30), (15, true, 30), (16, true, 30), (17, true, 30), (18, true, 30), (19, true, 30), (20, true, 30), (21, true, 30), (22, true, 30), (23, true, 750), (25, true, 750), (26, true, 30), (27, true, 750), (29, true, 30), (30, true, 125), (31, true, 250), (32, true, 250), (34, true, 30), (35, true, 30), (36, true, 30), (37, true, 750), (38, true, 3210), (39, true, 750), (44, true, 750), (45, true, 30), (46, true, 30), (47, true, 30), (48, true, 30), (49, true, 750), (51, true, 606), (52, true, 144), (53, true, 30), (55, true, 750), (56, true, 30), (57, true, 625), (59, true, 30), (60, true, 30), (61, true, 30), (62, true, 30), (64, true, 750), (65, true, 144), (66, true, 144), (67, true, 462), (68, true, 30), (69, true, 750), (70, true, 30), (71, true, 625), (73, true, 30), (74, true, 30), (75, true, 30), (76, true, 30), (79, true, 1500), (83, true, 125), (84, true, 500), (86, true, 606), (88, true, 894), (89, true, 30), (90, true, 750), (91, true, 114), (92, true, 144), (93, true, 144), (94, true, 894), (97, true, 432), (98, true, 540), (99, true, 210), (100, true, 625), (102, true, 30), (103, true, 500), (104, true, 125), (106, true, 30), (107, true, 250), (108, true, 125), (111, true, 780), (112, true, 780), (113, true, 750), (114, true, 30), (115, false, 30), (117, true, 750), (118, true, 750), (119, false, 30), (120, true, 750), (121, false, 30), (122, false, 3210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
