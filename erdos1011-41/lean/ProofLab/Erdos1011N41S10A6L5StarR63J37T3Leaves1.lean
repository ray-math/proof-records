import ProofLab.Erdos1011N41S10A6L5StarR63J37T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(809, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1065, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(809, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1065, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t3_sparse1)
    (cert := [(0, true, 15), (1, true, 15), (3, true, 15), (4, true, 15), (5, true, 15), (7, true, 15), (8, true, 5), (10, true, 1), (11, true, 7), (14, true, 1), (15, true, 7), (17, true, 8), (22, true, 5), (23, true, 15), (24, true, 7), (25, true, 1), (27, true, 8), (29, true, 8), (30, true, 8), (33, true, 8), (34, true, 8), (44, true, 8), (45, true, 8), (48, true, 7), (49, true, 1), (51, true, 13), (52, true, 15), (54, true, 15), (55, true, 15), (56, true, 15), (57, true, 15), (58, true, 15), (59, true, 15), (60, true, 15), (61, true, 15), (62, true, 15), (63, true, 15), (64, true, 15), (65, true, 15), (66, true, 15), (67, true, 15), (68, true, 15), (69, true, 6), (70, true, 7), (72, true, 7), (74, true, 15), (75, true, 6), (79, true, 10), (80, true, 10), (82, true, 5), (84, true, 15), (85, true, 8), (86, true, 2), (88, true, 15), (90, false, 20), (91, false, 20), (92, false, 20), (96, true, 190)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R63J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(809, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(809, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t3_sparse1)
    (cert := [(2, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 10), (9, true, 12), (12, true, 2), (13, true, 8), (15, true, 6), (16, true, 6), (18, true, 8), (19, true, 10), (20, true, 10), (21, true, 10), (25, true, 14), (26, true, 6), (28, true, 8), (29, true, 14), (30, true, 8), (31, true, 6), (32, true, 14), (34, true, 14), (35, true, 20), (36, true, 20), (37, true, 20), (38, true, 20), (39, true, 20), (40, true, 20), (41, true, 20), (42, true, 20), (43, true, 20), (44, true, 14), (46, true, 12), (47, true, 2), (49, true, 6), (50, true, 8), (51, true, 6), (52, true, 20), (53, true, 18), (54, true, 10), (55, true, 20), (68, true, 6), (69, true, 20), (71, true, 18), (73, true, 20), (74, true, 12), (76, true, 12), (77, true, 10), (78, true, 20), (81, true, 10), (83, true, 20), (85, true, 14), (86, true, 1), (87, true, 20), (89, true, 20), (90, false, 30), (91, false, 30), (92, false, 30), (95, true, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R63J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
