import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse9)
    (cert := [(0, true, 22), (1, true, 22), (3, true, 22), (4, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 44), (12, true, 2), (13, true, 2), (16, true, 2), (18, true, 2), (19, true, 2), (22, true, 18), (23, true, 22), (24, true, 18), (25, true, 10), (26, true, 22), (27, true, 284), (29, true, 22), (30, true, 22), (31, true, 22), (33, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (41, true, 68), (45, true, 2), (46, true, 2), (48, true, 2), (50, true, 68), (53, true, 2), (54, true, 22), (55, true, 22), (56, true, 22), (61, true, 2), (63, true, 68), (64, true, 22), (65, true, 22), (67, true, 22), (68, true, 22), (69, true, 22), (72, true, 22), (73, true, 2), (74, true, 22), (75, true, 16), (76, true, 12), (77, true, 18), (78, true, 68), (80, true, 2), (81, true, 31), (83, true, 22), (87, true, 22), (88, false, 284), (89, true, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse9)
    (cert := [(2, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (9, true, 8), (10, true, 142), (11, true, 10), (13, true, 4), (14, true, 6), (15, true, 10), (17, true, 10), (19, true, 8), (20, true, 2), (21, true, 160), (26, true, 370), (28, true, 8), (32, true, 700), (34, true, 10), (35, true, 362), (36, true, 10), (38, true, 10), (40, true, 10), (42, true, 160), (43, true, 4), (44, true, 6), (47, true, 10), (49, true, 10), (51, true, 160), (52, true, 10), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 118), (58, true, 8), (59, true, 8), (60, true, 2), (62, true, 160), (64, true, 8), (65, true, 8), (66, true, 8), (67, true, 126), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 126), (73, true, 10), (77, true, 160), (79, true, 160), (80, true, 10), (81, true, 65), (82, true, 8), (83, true, 8), (84, true, 8), (87, true, 370), (88, true, 8), (90, false, 700), (93, false, 362)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
