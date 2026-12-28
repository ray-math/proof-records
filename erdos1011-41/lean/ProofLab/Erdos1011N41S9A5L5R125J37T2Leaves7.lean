import ProofLab.Erdos1011N41S9A5L5R125J37T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t2_sparse7)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 2), (15, true, 1), (16, true, 8), (17, true, 1), (18, true, 1), (19, true, 2), (20, true, 2), (21, true, 1), (22, true, 2), (23, true, 2), (24, true, 10), (25, true, 8), (28, true, 2), (29, true, 1), (30, true, 2), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 4), (40, true, 1), (41, true, 2), (42, true, 1), (43, true, 1), (45, true, 2), (46, true, 2), (47, true, 14), (48, true, 8), (49, true, 2), (50, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(488, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(488, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t2_sparse7)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (9, true, 2), (10, true, 2), (12, true, 1), (13, true, 1), (15, true, 1), (17, true, 1), (18, true, 1), (19, true, 2), (21, true, 1), (22, true, 2), (23, true, 2), (24, true, 2), (26, true, 2), (27, true, 2), (29, true, 1), (30, true, 2), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 2), (39, true, 2), (40, true, 1), (41, true, 2), (42, true, 1), (44, true, 1), (46, true, 2), (47, true, 6), (49, true, 2), (50, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
