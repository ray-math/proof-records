import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse0)
    (cert := [(0, true, 14), (1, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (8, true, 245), (9, true, 14), (11, true, 42), (12, true, 2), (14, true, 4), (15, true, 6), (18, true, 6), (19, true, 14), (20, true, 14), (21, true, 14), (22, true, 14), (24, true, 6), (26, true, 56), (28, true, 14), (29, true, 14), (30, true, 14), (31, true, 14), (33, true, 6), (35, true, 6), (37, true, 511), (38, true, 259), (41, true, 6), (44, true, 4), (46, true, 2), (48, true, 56), (52, true, 6), (53, true, 56), (56, true, 56), (57, true, 2), (58, true, 4), (59, true, 2), (61, true, 4), (62, true, 6), (65, true, 56), (67, true, 6), (68, true, 56), (71, true, 56), (72, true, 6), (75, true, 2), (76, true, 4), (77, true, 14), (78, true, 14), (79, true, 14), (80, true, 14), (81, true, 6), (83, true, 14), (84, true, 14), (85, true, 28), (86, true, 56), (87, true, 2), (89, true, 4), (90, true, 4), (91, true, 2), (93, true, 6), (94, true, 112), (96, true, 6), (98, true, 63), (100, true, 49), (101, true, 112), (103, true, 6), (104, true, 6), (105, true, 22), (106, true, 14), (107, true, 14), (108, true, 14), (109, false, 511), (110, false, 259)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse0)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (7, true, 14), (10, true, 14), (11, true, 42), (13, true, 6), (16, true, 6), (17, true, 4), (18, true, 2), (19, true, 14), (20, true, 14), (22, true, 14), (23, true, 14), (25, true, 6), (27, true, 56), (28, true, 14), (29, true, 14), (30, true, 14), (32, true, 14), (34, true, 6), (35, true, 2), (36, true, 4), (37, true, 266), (39, true, 245), (40, true, 4), (42, true, 2), (43, true, 259), (45, true, 2), (47, true, 4), (49, true, 56), (50, true, 4), (51, true, 2), (54, true, 7), (55, true, 49), (56, true, 56), (57, true, 6), (60, true, 6), (62, true, 6), (63, true, 14), (64, true, 14), (65, true, 14), (66, true, 14), (67, true, 6), (68, true, 14), (69, true, 14), (70, true, 28), (71, true, 56), (73, true, 2), (74, true, 4), (75, true, 6), (79, true, 56), (82, true, 6), (83, true, 56), (86, true, 56), (87, true, 4), (88, true, 2), (91, true, 6), (92, true, 6), (95, true, 112), (97, true, 6), (99, true, 112), (101, true, 112), (102, true, 6), (104, true, 6), (105, true, 22), (106, true, 14), (107, true, 14), (108, true, 14), (109, false, 266), (110, true, 245), (111, false, 259)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
