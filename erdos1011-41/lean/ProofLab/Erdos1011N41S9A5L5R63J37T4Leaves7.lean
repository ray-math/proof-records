import ProofLab.Erdos1011N41S9A5L5R63J37T4Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t4_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t4_sparse7)
    (cert := [(2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 4), (15, true, 2), (16, true, 2), (17, true, 2), (20, true, 26), (23, true, 2), (24, true, 2), (25, true, 2), (29, true, 6), (34, true, 6), (36, true, 2), (37, true, 2), (38, true, 2), (43, true, 6), (44, true, 2), (45, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 6), (58, true, 3), (59, true, 2), (61, true, 6), (63, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t4_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t4_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t4_sparse7)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (7, true, 24), (8, true, 24), (10, true, 24), (11, true, 36), (12, true, 5), (13, true, 5), (14, true, 5), (16, true, 12), (18, true, 24), (19, true, 24), (21, true, 24), (22, true, 240), (23, true, 24), (24, true, 24), (25, true, 24), (26, true, 5), (27, true, 5), (28, true, 5), (30, true, 60), (31, true, 5), (32, true, 5), (33, true, 5), (35, true, 60), (36, true, 19), (37, true, 14), (38, true, 19), (39, true, 13), (40, true, 24), (41, true, 12), (42, true, 24), (44, true, 24), (45, true, 19), (46, true, 14), (47, true, 8), (48, true, 19), (49, true, 19), (50, true, 24), (51, true, 3), (54, true, 60), (56, true, 60), (57, true, 5), (58, true, 25), (59, true, 24), (60, true, 24), (61, true, 72), (63, true, 24), (64, false, 240)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t4_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
