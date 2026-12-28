import ProofLab.Erdos1011N41S10A6L5StarR63J37T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t3_sparse3)
    (cert := [(0, true, 20), (1, true, 20), (3, true, 20), (4, true, 20), (8, true, 20), (10, true, 20), (13, true, 16), (14, true, 16), (16, true, 16), (17, true, 15), (19, true, 12), (20, true, 4), (22, true, 16), (23, true, 4), (24, true, 12), (26, true, 8), (27, true, 8), (28, true, 12), (29, true, 4), (31, true, 16), (44, true, 4), (45, true, 12), (47, true, 12), (48, true, 4), (50, true, 12), (51, true, 4), (52, true, 20), (53, true, 20), (54, true, 20), (55, true, 20), (56, true, 20), (57, true, 20), (58, true, 20), (59, true, 20), (60, true, 20), (61, true, 20), (62, true, 20), (63, true, 20), (64, true, 16), (65, true, 20), (68, true, 5), (70, true, 10), (71, true, 8), (72, true, 8), (74, true, 20), (76, true, 8), (77, true, 8), (79, true, 20), (80, true, 15), (82, true, 10), (83, true, 5), (85, true, 3), (86, true, 5), (89, true, 2), (92, true, 20), (94, false, 15), (95, false, 15), (96, true, 225)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R63J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t3_sparse3)
    (cert := [(2, true, 24), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 24), (7, true, 6), (9, true, 30), (10, true, 30), (11, true, 10), (12, true, 10), (15, true, 20), (16, true, 20), (18, true, 6), (19, true, 20), (21, true, 20), (23, true, 10), (25, true, 10), (27, true, 20), (29, true, 20), (30, true, 20), (32, true, 30), (33, true, 30), (34, true, 30), (35, true, 30), (36, true, 30), (37, true, 30), (38, true, 30), (39, true, 30), (40, true, 30), (41, true, 30), (42, true, 30), (43, true, 30), (46, true, 20), (48, true, 10), (49, true, 10), (51, true, 20), (58, true, 6), (65, true, 10), (66, true, 30), (67, true, 10), (69, true, 6), (71, true, 10), (73, true, 20), (75, true, 20), (76, true, 30), (77, true, 10), (78, true, 10), (81, true, 6), (84, true, 6), (87, true, 7), (88, true, 6), (90, true, 2), (91, true, 30), (92, true, 6), (93, true, 30), (94, false, 6), (95, true, 354)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R63J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
