import ProofLab.Erdos1011N41S8L5R125J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse0)
    (cert := [(0, true, 101), (3, true, 72), (4, true, 59), (6, true, 64), (7, true, 72), (8, true, 72), (9, true, 57), (10, true, 29), (11, true, 43), (12, true, 100), (14, true, 36), (15, true, 36), (16, true, 28), (17, true, 1), (18, true, 36), (19, true, 343), (20, true, 28), (21, true, 1), (22, true, 28), (23, true, 28), (24, true, 28), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 29), (29, true, 36), (30, true, 29), (31, true, 5), (32, true, 67), (33, true, 36), (34, true, 36), (35, true, 37), (36, true, 6), (37, true, 65), (39, true, 72), (41, true, 1), (42, true, 15), (43, true, 14), (44, true, 1), (45, true, 507), (47, true, 29), (49, true, 29), (50, true, 29), (51, true, 29), (53, true, 72), (55, true, 72), (56, true, 29), (57, true, 1), (58, true, 29), (59, true, 1), (60, true, 29), (61, true, 65), (62, true, 1), (63, true, 29), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 29), (68, true, 36), (70, true, 73), (71, true, 73), (72, true, 72), (73, true, 28), (74, true, 1), (75, false, 29), (76, false, 343), (77, false, 108), (79, false, 543)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (13, true, 4), (14, true, 2), (15, true, 2), (18, true, 2), (19, true, 2), (29, true, 2), (32, true, 8), (34, true, 2), (36, true, 8), (38, true, 2), (39, true, 2), (40, true, 2), (46, true, 16), (48, true, 14), (52, true, 4), (54, true, 4), (61, true, 2), (68, true, 2), (69, true, 1), (70, true, 2), (71, true, 2), (76, false, 2), (77, false, 22), (79, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
