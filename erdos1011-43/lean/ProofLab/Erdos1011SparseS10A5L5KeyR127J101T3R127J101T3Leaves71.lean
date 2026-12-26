import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse71

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf71 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse71)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 84), (3, true, 84), (4, true, 84), (5, true, 84), (6, true, 84), (7, true, 84), (8, true, 84), (9, true, 70), (10, true, 24), (11, true, 24), (12, true, 154), (13, true, 154), (14, true, 154), (15, true, 24), (16, true, 24), (17, true, 24), (18, true, 24), (19, true, 24), (20, true, 84), (21, true, 14), (22, true, 56), (23, true, 84), (24, true, 42), (25, true, 28), (26, true, 84), (27, true, 70), (28, true, 24), (29, true, 12), (30, true, 12), (31, true, 24), (32, true, 24), (33, true, 84), (34, true, 70), (35, true, 84), (36, true, 42), (37, true, 28), (38, true, 84), (39, true, 14), (40, true, 56), (41, true, 24), (42, true, 24), (43, true, 24), (44, true, 24), (45, true, 308), (46, true, 24), (47, true, 308), (48, true, 154), (49, true, 308), (50, true, 154), (51, true, 24), (52, true, 12), (53, true, 12), (54, true, 12), (55, true, 12), (56, true, 24), (57, true, 24), (58, true, 24), (59, true, 53), (60, true, 84), (61, true, 84), (62, true, 84), (63, true, 84), (64, true, 84), (65, true, 84), (68, true, 84), (71, false, 1778)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse71_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

