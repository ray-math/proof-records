import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse6)
    (cert := [(0, true, 22), (1, true, 22), (3, true, 22), (4, true, 22), (7, true, 22), (8, true, 22), (9, true, 44), (12, true, 2), (17, true, 2), (23, true, 2), (28, true, 2), (29, true, 2), (30, true, 18), (31, true, 20), (33, true, 10), (34, true, 20), (36, true, 284), (39, true, 22), (41, true, 22), (42, true, 22), (43, true, 22), (45, true, 2), (50, true, 2), (54, true, 2), (55, true, 2), (56, true, 68), (62, true, 2), (66, true, 2), (67, true, 2), (68, true, 68), (73, true, 2), (74, true, 22), (75, true, 22), (77, true, 22), (80, true, 2), (81, true, 68), (83, true, 22), (84, true, 22), (87, true, 22), (90, true, 22), (91, true, 22), (93, true, 22), (95, true, 2), (97, true, 68), (101, true, 18), (102, true, 12), (104, true, 18), (105, true, 20), (108, true, 2), (109, true, 31), (111, true, 22), (112, true, 22), (116, false, 284), (117, true, 22), (118, true, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse6)
    (cert := [(0, true, 3), (2, true, 96), (4, true, 99), (5, true, 84), (6, true, 90), (7, true, 12), (8, true, 96), (9, true, 240), (10, true, 3), (11, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 112), (22, true, 56), (24, true, 168), (25, true, 84), (26, true, 84), (27, true, 3), (30, true, 48), (31, true, 96), (32, true, 96), (33, true, 96), (35, true, 3), (37, true, 96), (38, true, 1260), (40, true, 765), (44, true, 3), (46, true, 3), (47, true, 3), (48, true, 3), (49, true, 168), (51, true, 168), (52, true, 168), (53, true, 3), (57, true, 336), (58, true, 3), (59, true, 3), (60, true, 3), (61, true, 168), (63, true, 168), (64, true, 168), (65, true, 3), (69, true, 336), (70, true, 3), (71, true, 3), (72, true, 3), (74, true, 224), (75, true, 112), (76, true, 56), (78, true, 56), (79, true, 56), (82, true, 336), (83, true, 56), (84, true, 224), (85, true, 56), (86, true, 168), (88, true, 125), (89, true, 125), (92, true, 504), (94, true, 3), (96, true, 48), (98, true, 96), (99, true, 96), (100, true, 96), (103, true, 336), (106, true, 3), (107, true, 168), (110, true, 99), (111, true, 9), (112, true, 96), (113, true, 3), (114, false, 3), (115, false, 3), (116, true, 96), (117, false, 1260), (120, false, 765)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
