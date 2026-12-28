import ProofLab.Erdos1011N41S10A6L5StarR63J37T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 4 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 4 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t4_sparse0)
    (cert := [(0, true, 7), (1, true, 7), (2, true, 7), (3, true, 7), (4, true, 7), (5, true, 7), (6, true, 23), (7, true, 7), (8, true, 7), (9, true, 1), (10, true, 7), (11, true, 7), (12, true, 1), (25, true, 7), (26, true, 7), (27, true, 7), (28, true, 7), (29, true, 2), (31, true, 6), (32, true, 7), (33, true, 7), (34, true, 7), (35, true, 3), (36, true, 7), (37, true, 7), (38, true, 7), (39, true, 7), (40, true, 2), (41, true, 7), (42, true, 7), (43, true, 7), (44, true, 7), (46, true, 2), (47, true, 7), (49, true, 2), (50, true, 7), (51, true, 7), (52, true, 7), (54, true, 7), (56, true, 4), (57, true, 7), (58, true, 5), (59, true, 7), (60, true, 15), (62, true, 7), (63, false, 30), (64, false, 30), (65, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R63J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 4 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 4 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t4_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 32), (7, true, 6), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 2), (32, true, 4), (36, true, 8), (37, true, 8), (38, true, 8), (39, true, 8), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 8), (48, true, 6), (53, true, 4), (55, true, 2), (60, true, 3), (61, true, 17), (62, true, 8), (63, false, 6), (64, false, 6), (65, true, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R63J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
