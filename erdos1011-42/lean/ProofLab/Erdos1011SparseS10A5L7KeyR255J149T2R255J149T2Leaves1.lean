import ProofLab.Erdos1011SparseS10A5L7KeyR255J149T2R255J149T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R255J149t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R255J149t2_sparse1)
    (cert := [(21, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (73, false, 1), (75, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R255J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R255J149t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R255J149t2_sparse1)
    (cert := [(21, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (73, false, 1), (74, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R255J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R255J149t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R255J149t2_sparse1)
    (cert := [(0, true, 88), (2, true, 88), (3, true, 88), (4, true, 88), (5, true, 64), (6, true, 88), (8, true, 52), (9, true, 88), (10, true, 88), (11, true, 88), (12, true, 88), (13, true, 88), (14, true, 34), (15, true, 12), (16, true, 12), (17, true, 12), (18, true, 12), (19, true, 54), (20, true, 68), (22, true, 116), (23, true, 192), (24, true, 204), (25, true, 116), (33, true, 12), (34, true, 12), (35, true, 12), (36, true, 12), (37, true, 68), (38, true, 54), (39, true, 76), (40, true, 58), (41, true, 52), (42, true, 64), (43, true, 18), (44, true, 24), (45, true, 34), (46, true, 88), (47, true, 76), (48, true, 46), (49, true, 12), (50, true, 18), (51, true, 6), (52, true, 24), (53, true, 12), (54, true, 76), (55, true, 58), (56, true, 24), (57, true, 24), (58, true, 12), (59, true, 88), (60, true, 14), (61, true, 20), (62, true, 88), (63, true, 34), (64, true, 122), (66, true, 12), (67, true, 49), (68, true, 88), (69, true, 88), (70, true, 28), (71, true, 88), (72, true, 88), (73, true, 512), (74, false, 116)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R255J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R255J149t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R255J149t2_sparse1)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 10), (7, true, 16), (8, true, 6), (9, true, 18), (10, true, 2), (11, true, 2), (12, true, 18), (13, true, 18), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 18), (26, true, 18), (28, true, 14), (29, true, 18), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 18), (39, true, 14), (40, true, 8), (41, true, 6), (42, true, 10), (43, true, 6), (44, true, 8), (46, true, 18), (47, true, 14), (48, true, 4), (49, true, 4), (50, true, 6), (51, true, 2), (52, true, 8), (53, true, 4), (54, true, 14), (55, true, 8), (56, true, 8), (57, true, 8), (58, true, 4), (59, true, 18), (63, true, 18), (65, true, 18), (66, true, 4), (67, true, 5), (68, true, 18), (71, true, 18), (72, true, 18), (74, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R255J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

