import ProofLab.Erdos1011N41S8L5R125J37T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse1)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (4, true, 2), (5, true, 4), (6, true, 4), (8, true, 4), (11, true, 2), (12, true, 2), (13, true, 1), (16, true, 2), (28, true, 1), (30, true, 2), (32, true, 4), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 1), (39, true, 4), (40, true, 4), (41, true, 1), (42, true, 3), (43, true, 2), (49, true, 2), (51, true, 2), (58, true, 4), (59, true, 4), (64, true, 3), (71, true, 1), (72, true, 1), (73, true, 4), (74, true, 3), (80, false, 8), (81, true, 7)])
    (bcert := [(56, true, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse1)
    (cert := [(0, true, 5), (3, true, 4), (4, true, 3), (5, true, 5), (6, true, 4), (7, true, 5), (8, true, 4), (9, true, 1), (10, true, 1), (11, true, 2), (12, true, 2), (14, true, 1), (15, true, 1), (16, true, 2), (17, true, 1), (18, true, 1), (19, true, 14), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (29, true, 32), (31, true, 2), (33, true, 6), (34, true, 2), (35, true, 3), (37, true, 3), (39, true, 1), (44, true, 4), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 1), (49, true, 2), (50, true, 1), (52, true, 4), (53, true, 5), (54, true, 3), (55, true, 1), (56, true, 2), (57, true, 4), (59, true, 4), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 3), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 1), (69, true, 1), (70, true, 1), (72, true, 2), (73, true, 6), (74, true, 5), (75, true, 4), (76, true, 1), (77, true, 1), (79, false, 14), (80, true, 6), (81, false, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
