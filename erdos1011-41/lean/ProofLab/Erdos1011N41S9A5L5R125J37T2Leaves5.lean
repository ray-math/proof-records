import ProofLab.Erdos1011N41S9A5L5R125J37T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t2_sparse5)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 4), (8, true, 5), (9, true, 5), (10, true, 12), (11, true, 4), (12, true, 5), (13, true, 68), (15, true, 5), (16, true, 5), (17, true, 16), (19, true, 5), (21, true, 12), (22, true, 12), (23, true, 12), (25, true, 16), (26, true, 5), (27, true, 7), (28, true, 5), (29, true, 2), (30, true, 7), (31, true, 5), (32, true, 12), (33, true, 7), (34, true, 2), (36, true, 16), (37, true, 12), (38, true, 4), (39, true, 4), (40, true, 12), (42, true, 32), (43, true, 5), (44, true, 7), (45, true, 12), (46, true, 2), (47, true, 5), (48, true, 3), (49, true, 12), (50, true, 12), (52, true, 36), (53, false, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t2_sparse5)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 1), (9, true, 1), (10, true, 2), (12, true, 1), (14, true, 10), (15, true, 1), (16, true, 1), (18, true, 2), (19, true, 1), (20, true, 8), (21, true, 2), (22, true, 2), (23, true, 10), (24, true, 2), (26, true, 1), (27, true, 1), (28, true, 1), (30, true, 1), (31, true, 1), (32, true, 2), (33, true, 1), (35, true, 2), (37, true, 2), (39, true, 2), (41, true, 4), (43, true, 1), (44, true, 1), (45, true, 2), (47, true, 1), (49, true, 2), (50, true, 2), (51, false, 8), (52, true, 14), (53, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
