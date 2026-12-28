import ProofLab.Erdos1011N41S9A5L5R125J37T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t2_sparse6)
    (cert := [(0, true, 12), (1, true, 12), (3, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (10, true, 12), (11, true, 4), (12, true, 5), (13, true, 5), (15, true, 12), (16, true, 4), (17, true, 5), (18, true, 68), (19, true, 5), (20, true, 5), (22, true, 16), (24, true, 5), (25, true, 12), (26, true, 12), (27, true, 12), (29, true, 16), (31, true, 5), (32, true, 12), (33, true, 2), (34, true, 7), (35, true, 5), (36, true, 12), (37, true, 2), (38, true, 7), (39, true, 4), (40, true, 12), (41, true, 12), (42, true, 4), (44, true, 16), (46, true, 32), (48, true, 5), (49, true, 12), (50, true, 7), (51, true, 2), (52, true, 5), (53, true, 3), (54, true, 12), (56, true, 12), (57, true, 36), (58, false, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t2_sparse6)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (8, true, 2), (9, true, 2), (11, true, 4), (14, true, 2), (15, true, 2), (16, true, 2), (21, true, 32), (23, true, 6), (28, true, 2), (29, true, 2), (30, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (40, true, 6), (41, true, 2), (43, true, 4), (45, true, 6), (47, true, 12), (49, true, 2), (50, true, 2), (51, true, 2), (53, true, 3), (55, true, 2), (56, true, 2), (59, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
