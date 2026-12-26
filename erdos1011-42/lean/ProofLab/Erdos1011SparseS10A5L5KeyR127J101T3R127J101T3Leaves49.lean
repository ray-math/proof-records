import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse49

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse49)
    (cert := [(0, true, 154), (1, true, 154), (2, true, 154), (3, true, 154), (4, true, 154), (5, true, 154), (6, true, 154), (7, true, 98), (8, true, 42), (9, true, 56), (10, true, 66), (11, true, 66), (12, true, 66), (13, true, 14), (14, true, 84), (15, true, 98), (16, true, 98), (17, true, 98), (18, true, 98), (19, true, 66), (20, true, 66), (21, true, 66), (22, true, 70), (23, true, 28), (24, true, 98), (25, true, 98), (26, true, 98), (27, true, 66), (28, true, 66), (29, true, 66), (30, true, 70), (31, true, 28), (32, true, 98), (33, true, 42), (34, true, 56), (35, true, 98), (36, true, 88), (37, true, 88), (38, true, 44), (39, true, 98), (40, true, 22), (41, true, 154), (42, true, 44), (43, true, 88), (44, true, 88), (45, true, 44), (46, true, 56), (47, true, 42), (48, true, 98), (49, true, 98), (50, true, 98), (51, true, 98), (52, true, 10), (53, true, 56), (54, true, 11), (55, true, 154), (56, true, 154), (57, true, 154), (58, true, 154), (59, true, 154), (62, true, 154), (63, true, 154), (64, true, 154), (66, true, 154), (68, true, 110), (70, true, 154), (71, true, 88), (73, true, 88), (74, false, 826)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse49_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

