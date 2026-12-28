import ProofLab.Erdos1011N41S8L5R63J37T3Sparse68

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf136 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse68)
    (cert := [(0, true, 2), (1, true, 8), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 2), (7, true, 2), (9, true, 2), (11, true, 10), (13, true, 2), (14, true, 42), (15, true, 2), (17, true, 2), (19, true, 10), (20, true, 10), (21, true, 4), (22, true, 10), (23, true, 52), (24, true, 10), (25, true, 10), (26, true, 4), (27, true, 8), (28, true, 42), (30, true, 10), (31, true, 8), (32, true, 4), (34, true, 4), (36, true, 4), (37, true, 8), (40, true, 4), (41, true, 10), (42, true, 10), (43, true, 20), (45, true, 2), (46, true, 2), (48, true, 2), (50, true, 3), (51, true, 10), (52, true, 10), (53, true, 10), (54, true, 52), (55, true, 20), (56, true, 42), (57, true, 24), (58, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse68_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf137 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse68)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 6), (7, true, 6), (8, true, 2), (9, true, 6), (10, true, 2), (12, true, 34), (14, true, 10), (15, true, 6), (16, true, 2), (17, true, 6), (18, true, 2), (20, true, 10), (22, true, 10), (24, true, 10), (25, true, 10), (27, true, 16), (29, true, 10), (31, true, 4), (32, true, 4), (33, true, 2), (35, true, 12), (36, true, 4), (37, true, 4), (38, true, 8), (39, true, 12), (44, true, 10), (47, true, 1), (49, true, 4), (51, true, 10), (52, true, 10), (55, true, 20), (56, true, 10), (57, true, 20), (58, true, 10), (59, false, 40)])
    (bcert := [(300, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse68_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
