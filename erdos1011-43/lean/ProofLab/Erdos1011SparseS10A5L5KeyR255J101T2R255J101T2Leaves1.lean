import ProofLab.Erdos1011SparseS10A5L5KeyR255J101T2R255J101T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(920, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(952, (1 : Int))], some (1 : Int), none⟩, ⟨[(972, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(920, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(952, (1 : Int))], some (1 : Int), none⟩, ⟨[(972, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J101t2_sparse1)
    (cert := [(0, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, false, 1), (30, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(920, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(952, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(920, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(952, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J101t2_sparse1)
    (cert := [(2, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (19, false, 1), (29, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(920, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(920, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J101t2_sparse1)
    (cert := [(2, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (19, false, 1), (28, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(920, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(920, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J101t2_sparse1)
    (cert := [(1, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (18, false, 1), (27, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

