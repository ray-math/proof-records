import ProofLab.Erdos1011N41S10A5L5R255J229T3Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t3_sparse19)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 7), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 7), (11, true, 7), (12, true, 60), (13, true, 10), (14, true, 10), (15, true, 70), (16, true, 70), (17, true, 7), (21, true, 7), (22, true, 7), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 7), (27, true, 3), (28, true, 4), (29, true, 3), (30, true, 3), (31, true, 1), (32, true, 7), (33, true, 7), (34, true, 6), (35, true, 6), (36, true, 3), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 10), (41, true, 6), (42, true, 6), (43, true, 3), (44, true, 1), (45, true, 11), (46, true, 7), (47, true, 7), (48, true, 7), (49, true, 7), (50, true, 7), (51, true, 7), (52, true, 3), (53, true, 3), (54, true, 1), (55, true, 7), (56, true, 7), (57, true, 3), (58, true, 4), (59, true, 2), (60, true, 3), (61, true, 10), (62, true, 70), (63, true, 70), (64, true, 10), (65, true, 10), (66, true, 10), (67, true, 10), (68, true, 63), (69, true, 10), (70, false, 60), (72, true, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse19_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t3_sparse19)
    (cert := [(12, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (62, true, 1), (63, true, 1), (68, true, 1), (70, false, 1), (71, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse19_subset r hr


end ProofLab.Erdos1011N41
