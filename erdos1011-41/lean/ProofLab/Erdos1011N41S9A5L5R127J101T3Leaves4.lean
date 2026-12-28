import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse4)
    (cert := [(0, true, 14), (1, true, 133), (2, true, 133), (3, true, 100), (4, true, 26), (7, true, 7), (8, true, 7), (9, true, 140), (10, true, 140), (11, true, 140), (13, true, 40), (14, true, 63), (15, true, 63), (16, true, 63), (17, true, 40), (18, true, 40), (19, true, 140), (20, true, 147), (21, true, 147), (22, true, 7), (23, true, 140), (24, true, 63), (25, true, 820), (27, true, 63), (29, true, 63), (31, true, 40), (32, true, 40), (33, true, 40), (34, true, 40), (35, true, 180), (37, true, 77), (38, true, 77), (39, true, 49), (40, true, 40), (41, true, 77), (42, true, 77), (43, true, 49), (45, true, 126), (49, true, 84), (50, true, 77), (51, true, 42), (52, true, 126), (54, true, 40), (55, true, 40), (56, true, 180), (59, true, 40), (60, true, 40), (63, true, 180), (66, true, 40), (67, true, 20), (68, true, 20), (69, true, 140), (70, true, 180), (72, true, 40), (73, true, 23), (74, true, 7), (75, true, 7), (76, true, 7), (77, true, 140), (78, true, 140), (79, true, 147), (80, true, 114), (81, false, 40), (83, false, 180), (85, false, 7), (87, true, 140), (88, false, 820), (89, true, 394)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse4)
    (cert := [(3, true, 5), (5, true, 5), (6, true, 5), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 15), (14, true, 10), (15, true, 10), (16, true, 10), (23, true, 5), (24, true, 10), (26, true, 5), (27, true, 10), (28, true, 40), (30, true, 70), (36, true, 20), (37, true, 9), (39, true, 21), (41, true, 12), (42, true, 12), (43, true, 6), (44, true, 17), (45, true, 22), (46, true, 3), (47, true, 12), (48, true, 5), (50, true, 35), (52, true, 5), (53, true, 15), (57, true, 5), (58, true, 15), (61, true, 5), (62, true, 5), (64, true, 5), (65, true, 5), (68, true, 20), (71, true, 20), (73, true, 10), (75, true, 5), (76, true, 5), (79, true, 5), (80, true, 5), (83, false, 20), (87, true, 5), (88, true, 5), (90, false, 50), (91, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
