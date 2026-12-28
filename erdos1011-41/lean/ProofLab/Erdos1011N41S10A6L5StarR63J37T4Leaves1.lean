import ProofLab.Erdos1011N41S10A6L5StarR63J37T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 4 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 4 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t4_sparse1)
    (cert := [(1, true, 24), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 24), (7, true, 6), (10, true, 30), (12, true, 30), (13, true, 100), (14, true, 6), (28, true, 30), (29, true, 30), (30, true, 30), (31, true, 30), (32, true, 30), (33, true, 30), (34, true, 30), (35, true, 30), (36, true, 30), (37, true, 30), (38, true, 30), (39, true, 30), (40, true, 6), (42, true, 30), (44, true, 30), (45, true, 30), (46, true, 10), (48, true, 30), (50, true, 6), (52, true, 30), (54, true, 30), (55, true, 30), (56, true, 10), (59, true, 30), (60, true, 30), (61, true, 30), (62, true, 30), (63, true, 30), (64, true, 10), (66, true, 6), (68, true, 6), (70, true, 3), (72, true, 62), (73, true, 30), (74, true, 6), (75, true, 30), (76, false, 6), (77, true, 354)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R63J37t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 4 ++ [⟨[(841, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 4 ++ [⟨[(841, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t4_sparse1)
    (cert := [(0, true, 6), (2, true, 5), (3, true, 6), (4, true, 6), (6, true, 5), (8, true, 1), (9, true, 6), (11, true, 6), (12, true, 6), (13, true, 20), (15, true, 1), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 6), (35, true, 1), (41, true, 1), (42, true, 6), (43, true, 6), (45, true, 6), (47, true, 4), (49, true, 4), (51, true, 1), (52, true, 6), (53, true, 6), (55, true, 6), (57, true, 2), (58, true, 6), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 6), (65, true, 2), (67, true, 1), (69, true, 1), (71, true, 1), (72, true, 12), (73, true, 6), (74, true, 1), (76, true, 71)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R63J37t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
