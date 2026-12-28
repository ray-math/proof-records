import ProofLab.Erdos1011N41S10A5L5R125J37T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t2_sparse5)
    (cert := [(1, true, 63), (3, true, 63), (4, true, 63), (5, true, 63), (6, true, 63), (8, true, 63), (9, true, 63), (10, true, 23), (11, true, 63), (13, true, 9), (14, true, 40), (15, true, 40), (17, true, 45), (19, true, 27), (21, true, 34), (22, true, 6), (23, true, 63), (24, true, 63), (25, true, 232), (26, true, 63), (27, true, 232), (28, true, 169), (31, true, 40), (32, true, 40), (33, true, 9), (34, true, 63), (36, true, 40), (37, true, 40), (38, true, 40), (39, true, 63), (40, true, 9), (42, true, 40), (45, true, 63), (46, true, 9), (47, true, 40), (48, true, 23), (49, true, 26), (50, true, 40), (53, true, 23), (54, true, 40), (55, true, 112), (60, true, 54), (61, true, 18), (63, true, 63), (64, true, 9), (66, true, 9), (67, true, 63), (68, true, 17), (69, true, 23), (71, true, 3), (72, true, 63), (73, true, 23), (74, true, 23), (76, true, 20), (77, true, 16), (79, true, 63), (80, true, 63), (81, true, 126), (82, true, 295), (83, true, 232), (84, false, 169)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t2_sparse5)
    (cert := [(0, true, 5), (1, true, 10), (2, true, 5), (4, true, 10), (5, true, 5), (6, true, 10), (7, true, 5), (8, true, 10), (9, true, 5), (12, true, 10), (13, true, 24), (16, true, 6), (18, true, 10), (19, true, 10), (20, true, 8), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (29, true, 10), (30, true, 160), (35, true, 34), (41, true, 34), (43, true, 10), (44, true, 4), (45, true, 10), (46, true, 10), (48, true, 2), (50, true, 10), (51, true, 10), (52, true, 2), (53, true, 10), (56, true, 4), (57, true, 10), (58, true, 10), (59, true, 10), (62, true, 34), (63, true, 10), (65, true, 24), (67, true, 34), (70, true, 4), (72, true, 10), (73, true, 10), (75, true, 10), (77, true, 17), (78, true, 10), (79, true, 10), (80, true, 5), (81, true, 20), (82, true, 20), (83, true, 10), (84, true, 10), (85, false, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
