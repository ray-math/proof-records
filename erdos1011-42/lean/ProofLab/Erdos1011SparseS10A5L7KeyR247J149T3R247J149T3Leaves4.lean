import ProofLab.Erdos1011SparseS10A5L7KeyR247J149T3R247J149T3Sparse4

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t3_sparse4)
    (cert := [(12, true, 1), (23, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (64, true, 1), (68, false, 1), (69, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t3_sparse4)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 1), (16, true, 1), (17, true, 1), (19, true, 2), (24, true, 2), (25, true, 1), (26, true, 2), (31, true, 1), (32, true, 1), (33, true, 2), (34, true, 1), (37, true, 1), (38, true, 2), (41, true, 1), (42, true, 1), (43, true, 1), (45, true, 1), (47, true, 2), (48, true, 1), (49, true, 2), (50, true, 1), (52, true, 1), (53, true, 2), (55, true, 1), (56, true, 2), (58, true, 2), (59, true, 2), (61, true, 2), (62, true, 1), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 3), (68, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t3_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t3_sparse4)
    (cert := [(0, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 1), (15, true, 1), (18, true, 1), (20, true, 2), (21, true, 2), (22, true, 2), (31, true, 1), (32, true, 1), (33, true, 2), (34, true, 1), (35, true, 1), (36, true, 1), (39, true, 2), (40, true, 1), (44, true, 2), (45, true, 1), (46, true, 2), (48, true, 1), (50, true, 2), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (55, true, 1), (56, true, 2), (57, true, 2), (59, true, 2), (60, true, 2), (62, true, 1), (63, true, 2), (65, true, 2), (66, true, 4), (67, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

