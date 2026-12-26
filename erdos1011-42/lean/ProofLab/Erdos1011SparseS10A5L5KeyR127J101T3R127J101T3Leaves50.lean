import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse50

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse50)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 42), (8, true, 16), (9, true, 16), (10, true, 21), (11, true, 21), (12, true, 21), (13, true, 16), (14, true, 10), (15, true, 6), (16, true, 16), (17, true, 10), (18, true, 6), (19, true, 16), (20, true, 21), (21, true, 21), (22, true, 21), (23, true, 16), (24, true, 16), (25, true, 16), (26, true, 8), (27, true, 8), (28, true, 21), (29, true, 21), (30, true, 21), (31, true, 16), (32, true, 4), (33, true, 12), (34, true, 16), (35, true, 16), (36, true, 21), (37, true, 21), (38, true, 21), (39, true, 10), (40, true, 6), (41, true, 21), (42, true, 42), (43, true, 63), (44, true, 16), (45, true, 4), (46, true, 12), (47, true, 16), (48, true, 16), (49, true, 16), (50, true, 16), (51, true, 5), (52, true, 42), (53, true, 42), (54, true, 42), (55, true, 42), (56, true, 84), (57, true, 42), (58, true, 84), (59, false, 42), (61, true, 84), (62, true, 84), (63, true, 84), (65, true, 84), (66, true, 63), (67, true, 84), (69, true, 84), (70, true, 21), (71, true, 21), (72, true, 21), (73, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse50_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

