import ProofLab.Erdos1011N41S8L5R63J37T4Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse8)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 3), (3, true, 7), (7, true, 6), (9, true, 6), (13, true, 1), (14, true, 3), (16, true, 3), (18, true, 3), (19, true, 1), (22, true, 6), (23, true, 6), (24, true, 6), (28, true, 1), (30, true, 1), (31, true, 1), (32, true, 30), (33, true, 3), (36, true, 3), (38, true, 12), (40, true, 1), (44, true, 6), (48, true, 1), (50, true, 1), (51, true, 1), (52, true, 23), (53, true, 24), (55, true, 2), (56, true, 7), (58, true, 6), (60, true, 4), (61, true, 4), (62, true, 1), (64, true, 4), (65, true, 2), (67, true, 9), (68, true, 6), (69, true, 1), (71, true, 6), (74, true, 6), (75, true, 12), (78, true, 3), (81, true, 1), (83, true, 1), (85, true, 4), (86, true, 3), (89, true, 5), (90, true, 7), (91, true, 6), (92, true, 1), (94, true, 23), (95, false, 24), (96, true, 30), (97, false, 15), (98, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse8)
    (cert := [(0, true, 2), (3, true, 32), (4, true, 4), (5, true, 28), (6, true, 18), (7, true, 26), (8, true, 28), (9, true, 12), (10, true, 2), (11, true, 30), (12, true, 2), (15, true, 30), (17, true, 2), (20, true, 30), (21, true, 2), (22, true, 30), (24, true, 62), (25, true, 2), (26, true, 2), (27, true, 2), (29, true, 2), (32, true, 184), (34, true, 426), (35, true, 30), (37, true, 2), (39, true, 32), (41, true, 30), (42, true, 2), (43, true, 30), (44, true, 62), (45, true, 2), (46, true, 2), (47, true, 2), (49, true, 2), (52, true, 186), (53, true, 154), (54, true, 30), (55, true, 2), (57, true, 30), (59, true, 62), (60, true, 30), (61, true, 2), (63, true, 2), (66, true, 32), (70, true, 30), (71, true, 62), (72, true, 2), (73, true, 62), (76, true, 94), (77, true, 2), (78, true, 20), (79, true, 12), (80, true, 2), (82, true, 2), (84, true, 30), (87, true, 15), (88, true, 1), (89, true, 32), (90, true, 32), (91, true, 30), (93, true, 2), (94, true, 186), (95, false, 184), (96, true, 184), (97, true, 32), (98, false, 426)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
