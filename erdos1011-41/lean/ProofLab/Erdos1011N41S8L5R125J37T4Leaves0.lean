import ProofLab.Erdos1011N41S8L5R125J37T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t4_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (5, true, 2), (6, true, 4), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (19, true, 4), (20, true, 2), (21, true, 26), (23, true, 8), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 4), (39, true, 4), (42, true, 2), (43, true, 2), (44, true, 2), (46, true, 2), (48, true, 2), (50, true, 2), (51, true, 1), (52, true, 4), (53, true, 4), (54, true, 2), (56, true, 2), (57, false, 2), (59, false, 28)])
    (bcert := [(294, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t4_sparse0)
    (cert := [(0, true, 10), (2, true, 6), (3, true, 6), (4, true, 4), (5, true, 6), (6, true, 24), (9, true, 4), (11, true, 18), (12, true, 4), (14, true, 4), (16, true, 4), (18, true, 10), (19, true, 6), (20, true, 6), (22, true, 6), (25, true, 10), (26, true, 10), (27, true, 10), (29, true, 2), (30, true, 2), (34, true, 10), (35, true, 6), (37, true, 4), (38, true, 4), (40, true, 2), (41, true, 2), (45, true, 4), (47, true, 4), (49, true, 4), (51, true, 15), (52, true, 10), (53, true, 10), (54, true, 6), (55, true, 4), (57, false, 4), (58, false, 18), (59, true, 6), (60, false, 34)])
    (bcert := [(238, false, 8), (294, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
