import ProofLab.Erdos1011N41S10A5L5R63J37T3Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t3_sparse13)
    (cert := [(5, true, 4), (15, true, 4), (16, true, 22), (23, true, 4), (25, true, 4), (26, true, 22), (28, true, 26), (29, true, 22), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 2), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 2), (55, true, 4), (56, true, 4), (57, true, 22), (62, true, 11), (66, true, 4), (67, true, 26), (68, true, 26), (70, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t3_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t3_sparse13)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 7), (3, true, 7), (4, true, 7), (5, true, 7), (6, true, 1), (7, true, 7), (8, true, 7), (9, true, 7), (10, true, 7), (11, true, 7), (12, true, 3), (13, true, 1), (14, true, 3), (16, true, 7), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 7), (24, true, 7), (25, true, 7), (26, true, 7), (27, true, 7), (28, true, 7), (30, true, 7), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (47, true, 4), (48, true, 6), (49, true, 4), (50, true, 1), (55, true, 7), (56, true, 7), (58, true, 7), (59, true, 7), (60, true, 1), (61, true, 1), (62, true, 6), (63, true, 1), (64, true, 7), (65, true, 7), (66, true, 7), (67, true, 21), (68, true, 7), (69, true, 7), (70, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t3_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
