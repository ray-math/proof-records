import ProofLab.Erdos1011N41S8L5R125J37T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t4_sparse2)
    (cert := [(0, true, 5), (2, true, 2), (5, true, 4), (6, true, 2), (7, true, 4), (8, true, 3), (9, true, 3), (10, true, 2), (11, true, 1), (15, true, 1), (16, true, 14), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (24, true, 4), (25, true, 4), (27, true, 1), (29, true, 4), (30, true, 5), (31, true, 5), (32, true, 5), (40, true, 4), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (46, true, 4), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (65, true, 2), (66, true, 5), (67, true, 5), (68, true, 4), (69, true, 1), (70, false, 1), (71, false, 14), (72, true, 5), (73, true, 6), (74, true, 4), (75, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t4_sparse2)
    (cert := [(1, true, 2), (3, true, 2), (4, true, 1), (5, true, 2), (7, true, 4), (8, true, 1), (9, true, 4), (10, true, 3), (12, true, 4), (13, true, 2), (14, true, 4), (17, true, 4), (23, true, 22), (26, true, 6), (28, true, 4), (29, true, 4), (31, true, 4), (33, true, 4), (34, true, 6), (35, true, 4), (36, true, 2), (37, true, 4), (38, true, 2), (39, true, 14), (45, true, 4), (46, true, 4), (55, true, 3), (56, true, 3), (64, true, 3), (65, true, 1), (67, true, 4), (68, true, 3), (71, true, 4), (72, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
