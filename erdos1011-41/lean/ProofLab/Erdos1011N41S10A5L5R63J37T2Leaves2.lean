import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(814, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(814, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse2)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (9, true, 42), (10, true, 6), (11, true, 6), (12, true, 4), (13, true, 2), (14, true, 56), (16, true, 6), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 14), (22, true, 14), (23, true, 14), (24, true, 14), (26, true, 6), (27, true, 6), (28, true, 266), (31, true, 6), (33, true, 6), (34, true, 14), (35, true, 14), (36, true, 28), (38, true, 6), (39, true, 14), (40, true, 14), (41, true, 14), (42, true, 14), (45, true, 245), (49, true, 56), (50, true, 4), (51, true, 2), (52, true, 2), (53, true, 4), (54, true, 259), (57, true, 6), (58, true, 56), (60, true, 6), (62, true, 56), (63, true, 56), (64, true, 6), (65, true, 6), (66, true, 7), (68, true, 49), (69, true, 2), (70, true, 2), (71, true, 2), (73, true, 56), (74, true, 56), (75, true, 6), (76, true, 4), (77, true, 2), (78, true, 2), (79, true, 4), (80, true, 112), (83, true, 6), (85, true, 112), (86, true, 112), (87, true, 6), (88, true, 6), (89, true, 22), (90, true, 14), (91, true, 14), (92, true, 14), (93, false, 266), (97, true, 245), (98, false, 259)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(814, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(814, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse2)
    (cert := [(3, true, 22), (8, true, 22), (9, true, 6), (15, true, 6), (18, true, 4), (20, true, 2), (25, true, 6), (28, true, 30), (29, true, 22), (30, true, 22), (32, true, 22), (37, true, 6), (39, true, 6), (43, true, 22), (44, true, 22), (45, true, 22), (46, true, 16), (47, true, 22), (48, true, 16), (49, true, 6), (55, true, 22), (56, true, 22), (59, true, 6), (61, true, 6), (63, true, 6), (67, true, 6), (72, true, 6), (74, true, 6), (81, true, 10), (82, true, 2), (84, true, 12), (86, true, 12), (89, true, 3), (93, false, 30), (94, true, 44), (95, true, 22), (97, true, 120), (98, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
