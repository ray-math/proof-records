import ProofLab.Erdos1011N41S10A5L5R125J37T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t2_sparse2)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 9), (6, true, 2), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 14), (20, true, 2), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 4), (28, true, 4), (29, true, 4), (30, true, 5), (31, true, 94), (37, true, 18), (45, true, 18), (47, true, 2), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 4), (53, true, 1), (54, true, 4), (55, true, 4), (56, true, 9), (59, true, 4), (60, true, 2), (62, true, 4), (63, true, 4), (64, true, 4), (66, true, 18), (69, true, 18), (72, true, 18), (76, true, 4), (77, true, 2), (78, true, 4), (79, true, 4), (80, true, 4), (84, true, 9), (85, true, 4), (86, true, 4), (87, true, 2), (88, true, 8), (89, false, 5), (91, false, 94)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t2_sparse2)
    (cert := [(1, true, 16), (4, true, 16), (5, true, 210), (6, true, 16), (8, true, 16), (9, true, 16), (10, true, 16), (12, true, 26), (13, true, 6), (14, true, 4), (15, true, 16), (16, true, 16), (17, true, 16), (18, true, 10), (19, true, 16), (20, true, 32), (25, true, 12), (26, true, 14), (27, true, 16), (28, true, 128), (29, true, 16), (30, true, 194), (32, true, 16), (33, true, 112), (34, true, 42), (35, true, 42), (36, true, 32), (38, true, 16), (39, true, 6), (40, true, 20), (41, true, 42), (42, true, 42), (43, true, 16), (44, true, 16), (46, true, 42), (47, true, 32), (52, true, 42), (56, true, 84), (57, true, 16), (58, true, 26), (61, true, 68), (64, true, 16), (65, true, 32), (67, true, 16), (68, true, 16), (70, true, 16), (71, true, 16), (73, true, 16), (74, true, 10), (75, true, 16), (80, true, 2), (81, true, 82), (82, true, 11), (83, true, 10), (86, true, 16), (87, true, 16), (88, true, 144), (89, false, 194), (91, true, 16), (92, false, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
