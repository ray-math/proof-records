import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse4)
    (cert := [(0, true, 264), (2, true, 264), (4, true, 264), (5, true, 264), (6, true, 264), (7, true, 264), (8, true, 264), (9, true, 110), (11, true, 264), (12, true, 264), (13, true, 44), (14, true, 54), (15, true, 54), (16, true, 110), (17, true, 44), (18, true, 54), (19, true, 154), (22, true, 154), (23, true, 4), (24, true, 50), (25, true, 46), (26, true, 8), (27, true, 210), (28, true, 152), (31, true, 2036), (32, true, 264), (33, true, 1298), (36, true, 54), (37, true, 154), (39, true, 54), (41, true, 154), (43, true, 154), (44, true, 54), (45, true, 54), (46, true, 362), (47, true, 154), (48, true, 54), (49, true, 154), (51, true, 154), (53, true, 54), (54, true, 54), (55, true, 362), (56, true, 54), (57, true, 110), (59, true, 66), (60, true, 110), (61, true, 176), (62, true, 54), (63, true, 362), (66, true, 462), (71, true, 264), (72, true, 110), (74, true, 88), (77, true, 54), (78, true, 362), (81, true, 156), (82, true, 206), (85, true, 27), (86, true, 127), (87, true, 264), (88, true, 264), (89, true, 264), (90, false, 2036), (92, true, 264), (93, false, 1298)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse4)
    (cert := [(0, true, 28), (1, true, 28), (2, true, 146), (3, true, 28), (5, true, 146), (7, true, 28), (10, true, 28), (13, true, 70), (17, true, 98), (19, true, 98), (20, true, 28), (21, true, 28), (22, true, 42), (27, true, 28), (28, true, 28), (29, true, 14), (30, true, 28), (31, true, 510), (32, true, 28), (34, true, 146), (35, true, 434), (38, true, 98), (40, true, 98), (42, true, 98), (46, true, 98), (47, true, 98), (50, true, 98), (52, true, 98), (55, true, 98), (57, true, 146), (58, true, 48), (61, true, 2), (63, true, 98), (64, true, 48), (65, true, 48), (67, true, 6), (68, true, 48), (69, true, 46), (70, true, 118), (73, true, 196), (75, true, 28), (76, true, 70), (78, true, 98), (79, true, 28), (80, true, 14), (81, true, 28), (83, true, 28), (84, true, 49), (88, true, 28), (90, false, 510), (91, false, 216), (92, true, 28), (93, true, 146), (94, false, 434)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
