import ProofLab.Erdos1011N41S10A6L5StarR63J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(809, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1065, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(809, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1065, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t3_sparse0)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 66), (7, true, 6), (8, true, 2), (9, true, 6), (10, true, 6), (11, true, 2), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 2), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 462), (30, true, 14), (31, true, 14), (32, true, 14), (33, true, 14), (34, true, 14), (35, true, 14), (36, true, 4), (37, true, 6), (38, true, 4), (39, true, 4), (40, true, 6), (41, true, 2), (42, true, 2), (43, true, 4), (44, true, 6), (45, true, 4), (52, true, 86), (58, true, 86), (63, true, 86), (68, true, 6), (69, true, 66), (72, true, 6), (74, true, 6), (76, true, 60), (78, true, 7), (79, true, 29), (80, true, 6), (81, false, 72), (82, false, 72), (83, false, 72), (87, false, 72), (88, false, 462)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(809, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1065, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(809, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1065, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t3_sparse0)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 46), (17, true, 2), (20, true, 12), (21, true, 12), (22, true, 12), (23, true, 12), (24, true, 6), (27, true, 2), (29, true, 12), (46, true, 12), (47, true, 12), (48, true, 12), (49, true, 12), (50, true, 8), (51, true, 2), (53, true, 12), (54, true, 12), (55, true, 12), (56, true, 12), (57, true, 10), (59, true, 12), (60, true, 12), (61, true, 12), (62, true, 12), (64, true, 10), (65, true, 12), (66, true, 10), (67, true, 12), (68, true, 12), (70, true, 12), (71, true, 12), (72, true, 12), (73, true, 6), (74, true, 12), (75, true, 4), (77, true, 12), (79, true, 29), (80, true, 12), (81, false, 58), (82, false, 58), (83, false, 58), (87, false, 58), (88, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
