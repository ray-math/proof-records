import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse5)
    (cert := [(7, true, 10), (11, true, 10), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 10), (24, true, 50), (26, true, 40), (29, true, 50), (32, true, 40), (37, true, 10), (41, true, 10), (42, true, 10), (45, true, 50), (49, true, 10), (53, true, 10), (54, true, 10), (57, true, 10), (61, true, 10), (64, true, 10), (68, true, 20), (73, true, 20), (74, true, 20), (77, true, 5), (79, true, 50), (81, true, 40), (84, false, 50), (85, true, 40), (86, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse5)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 6), (3, true, 1), (4, true, 10), (5, true, 1), (6, true, 5), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (12, true, 2), (13, true, 1), (17, true, 2), (21, true, 2), (22, true, 1), (23, true, 1), (24, true, 19), (25, true, 9), (26, true, 15), (27, true, 6), (28, true, 6), (29, true, 9), (30, true, 1), (31, true, 6), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 1), (38, true, 2), (39, true, 1), (40, true, 2), (42, true, 2), (43, true, 1), (44, true, 1), (46, true, 6), (47, true, 6), (48, true, 1), (50, true, 2), (51, true, 1), (52, true, 2), (54, true, 2), (55, true, 1), (56, true, 1), (58, true, 2), (59, true, 1), (60, true, 2), (62, true, 1), (63, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (69, true, 4), (70, true, 1), (71, true, 2), (72, true, 2), (74, true, 4), (75, true, 1), (76, true, 1), (78, true, 1), (79, true, 19), (80, false, 9), (81, true, 15), (82, true, 6), (83, true, 6), (84, false, 9), (85, true, 30), (86, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
