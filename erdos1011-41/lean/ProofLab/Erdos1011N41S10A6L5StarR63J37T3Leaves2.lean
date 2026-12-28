import ProofLab.Erdos1011N41S10A6L5StarR63J37T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(809, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(809, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t3_sparse2)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (7, true, 20), (8, true, 20), (9, true, 10), (10, true, 14), (11, true, 6), (13, true, 2), (14, true, 6), (15, true, 14), (18, true, 20), (20, true, 10), (21, true, 2), (22, true, 12), (23, true, 20), (24, true, 20), (25, true, 20), (26, true, 20), (27, true, 20), (28, true, 20), (29, true, 20), (30, true, 20), (31, true, 20), (32, true, 14), (36, true, 14), (37, true, 6), (38, true, 8), (41, true, 14), (42, true, 2), (44, true, 12), (45, true, 14), (55, true, 14), (57, true, 6), (58, true, 8), (59, true, 20), (60, true, 4), (62, true, 12), (63, true, 8), (65, true, 10), (67, true, 20), (69, true, 6), (70, true, 18), (71, true, 20), (73, true, 6), (74, true, 20), (75, true, 18), (78, true, 10), (80, true, 20), (82, true, 20), (83, true, 10), (84, true, 14), (85, true, 1), (87, true, 20), (88, false, 30), (89, false, 30), (90, false, 30), (92, true, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R63J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t3_sparse2)
    (cert := [(2, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 10), (10, true, 14), (12, true, 14), (15, true, 6), (16, true, 8), (17, true, 10), (19, true, 10), (20, true, 10), (21, true, 2), (22, true, 12), (33, true, 12), (34, true, 2), (35, true, 14), (37, true, 6), (38, true, 8), (39, true, 6), (40, true, 8), (42, true, 12), (43, true, 2), (45, true, 14), (46, true, 20), (47, true, 20), (48, true, 20), (49, true, 20), (50, true, 20), (51, true, 20), (52, true, 20), (53, true, 20), (54, true, 20), (56, true, 14), (57, true, 14), (59, true, 20), (60, true, 4), (61, true, 20), (64, true, 20), (66, true, 10), (68, true, 20), (69, true, 6), (72, true, 18), (74, true, 20), (76, true, 6), (77, true, 18), (79, true, 10), (80, true, 20), (81, true, 20), (83, true, 10), (84, true, 14), (85, true, 1), (86, true, 20), (88, false, 30), (89, false, 30), (90, false, 30), (91, true, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R63J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
