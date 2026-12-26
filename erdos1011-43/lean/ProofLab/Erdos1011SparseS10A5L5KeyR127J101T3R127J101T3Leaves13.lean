import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse13

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse13)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 12), (3, true, 14), (4, true, 6), (5, true, 8), (6, true, 2), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 14), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 14), (16, true, 14), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 8), (21, true, 8), (22, true, 8), (23, true, 14), (24, true, 14), (25, true, 14), (26, true, 14), (27, true, 2), (28, true, 6), (29, true, 6), (30, true, 2), (31, true, 6), (32, true, 2), (33, true, 14), (34, true, 14), (35, true, 14), (36, true, 14), (37, true, 6), (38, true, 12), (39, true, 4), (40, true, 14), (41, true, 14), (42, true, 4), (43, true, 4), (44, true, 2), (45, true, 14), (46, true, 4), (47, true, 4), (48, true, 2), (49, true, 14), (50, true, 14), (51, true, 14), (52, true, 14), (53, true, 14), (54, true, 1), (55, true, 6), (56, true, 14), (57, true, 14), (58, true, 14), (59, true, 14), (60, true, 14), (61, false, 120), (63, true, 14), (64, true, 14), (66, true, 14), (67, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

