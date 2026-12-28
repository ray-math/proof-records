import ProofLab.Erdos1011N41S8L5R63J37T4Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse10)
    (cert := [(0, true, 70), (1, true, 32), (2, true, 45), (3, true, 70), (4, true, 28), (6, true, 77), (7, true, 70), (8, true, 49), (9, true, 10), (10, true, 7), (12, true, 10), (17, true, 7), (18, true, 10), (19, true, 7), (20, true, 10), (21, true, 60), (22, true, 20), (23, true, 7), (24, true, 7), (25, true, 7), (26, true, 7), (28, true, 500), (30, true, 10), (34, true, 70), (35, true, 7), (36, true, 10), (37, true, 7), (38, true, 10), (39, true, 80), (41, true, 7), (42, true, 7), (43, true, 7), (44, true, 7), (45, true, 77), (46, true, 77), (47, true, 77), (48, true, 70), (50, true, 10), (52, true, 80), (53, true, 70), (58, true, 70), (61, true, 7), (63, true, 10), (64, true, 30), (65, true, 50), (66, true, 7), (68, true, 80), (70, true, 150), (72, true, 7), (73, true, 17), (74, true, 7), (75, true, 7), (76, true, 10), (80, true, 5), (81, true, 30), (82, true, 60), (83, true, 77), (84, true, 70), (86, true, 7), (87, true, 77), (88, true, 144), (89, false, 500), (90, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse10)
    (cert := [(0, true, 20), (1, true, 4), (2, true, 16), (4, true, 2), (5, true, 16), (6, true, 18), (8, true, 18), (10, true, 2), (11, true, 12), (13, true, 12), (14, true, 2), (15, true, 6), (16, true, 12), (17, true, 6), (21, true, 4), (24, true, 2), (27, true, 78), (29, true, 18), (31, true, 12), (32, true, 2), (33, true, 6), (34, true, 12), (35, true, 6), (40, true, 4), (42, true, 2), (46, true, 18), (47, true, 18), (49, true, 30), (51, true, 4), (53, true, 6), (54, true, 6), (55, true, 18), (56, true, 2), (57, true, 24), (58, true, 8), (59, true, 8), (60, true, 2), (61, true, 4), (62, true, 20), (64, true, 4), (67, true, 4), (69, true, 6), (71, true, 16), (73, true, 2), (77, true, 3), (78, true, 4), (79, true, 2), (82, true, 18), (83, true, 18), (84, true, 18), (85, true, 2), (88, true, 36), (89, true, 18), (90, false, 90)])
    (bcert := [(308, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
