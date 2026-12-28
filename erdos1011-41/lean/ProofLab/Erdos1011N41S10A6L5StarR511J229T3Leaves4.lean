import ProofLab.Erdos1011N41S10A6L5StarR511J229T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t3_sparse4)
    (cert := [(12, true, 1), (15, true, 1), (16, true, 1), (61, true, 1), (67, false, 1), (68, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t3_sparse4)
    (cert := [(0, true, 6), (1, true, 18), (2, true, 12), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 6), (10, true, 12), (11, true, 8), (13, true, 18), (14, true, 18), (17, true, 6), (18, true, 16), (19, true, 16), (20, true, 14), (21, true, 16), (22, true, 14), (23, true, 8), (24, true, 8), (25, true, 8), (26, true, 2), (27, true, 2), (28, true, 4), (29, true, 8), (30, true, 10), (31, true, 16), (32, true, 6), (33, true, 6), (34, true, 16), (35, true, 10), (36, true, 2), (37, true, 2), (38, true, 12), (39, true, 2), (40, true, 4), (41, true, 4), (42, true, 6), (43, true, 12), (44, true, 2), (45, true, 4), (46, true, 4), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 6), (54, true, 1), (55, true, 2), (56, true, 18), (57, true, 18), (58, true, 18), (59, true, 18), (60, true, 18), (61, true, 10), (62, true, 18), (67, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse4_subset r hr


end ProofLab.Erdos1011N41
