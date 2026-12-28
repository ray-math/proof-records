import ProofLab.Erdos1011N41S10A5L5R511J229T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(461, (1 : Int))], some (1 : Int), none⟩, ⟨[(462, (1 : Int))], some (1 : Int), none⟩, ⟨[(468, (1 : Int))], some (1 : Int), none⟩, ⟨[(470, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(461, (1 : Int))], some (1 : Int), none⟩, ⟨[(462, (1 : Int))], some (1 : Int), none⟩, ⟨[(468, (1 : Int))], some (1 : Int), none⟩, ⟨[(470, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R511J229t2_sparse7)
    (cert := [(0, true, 5), (1, true, 5), (3, true, 5), (4, true, 10), (5, true, 5), (8, true, 5), (9, true, 10), (10, true, 5), (11, true, 10), (12, true, 10), (13, true, 10), (15, true, 10), (16, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 20), (24, true, 20), (25, true, 10), (26, true, 10), (27, true, 8), (28, true, 2), (29, true, 10), (30, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 6), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 4), (47, true, 2), (48, true, 6), (49, true, 10), (52, true, 10), (54, true, 5), (55, true, 10), (56, true, 10), (57, true, 10), (58, true, 10), (59, true, 20), (61, true, 10), (66, false, 10), (67, true, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R511J229t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(461, (1 : Int))], some (1 : Int), none⟩, ⟨[(462, (1 : Int))], some (1 : Int), none⟩, ⟨[(468, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(461, (1 : Int))], some (1 : Int), none⟩, ⟨[(462, (1 : Int))], some (1 : Int), none⟩, ⟨[(468, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R511J229t2_sparse7)
    (cert := [(1, true, 5), (2, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 10), (7, true, 10), (8, true, 5), (9, true, 10), (10, true, 5), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (17, true, 10), (18, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (29, true, 10), (30, true, 6), (31, true, 4), (32, true, 10), (34, true, 10), (35, true, 10), (37, true, 10), (38, true, 10), (40, true, 10), (41, true, 10), (42, true, 4), (43, true, 4), (44, true, 2), (45, true, 4), (46, true, 4), (48, true, 10), (49, true, 10), (50, true, 4), (51, true, 4), (53, true, 2), (54, true, 5), (56, true, 10), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 5), (66, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R511J229t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
