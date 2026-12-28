import ProofLab.Erdos1011N41S10A5L5R509J229T3Sparse27

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t3_leaf54 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J229t3_sparse27)
    (cert := [(1, true, 5), (2, true, 5), (3, true, 10), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (9, true, 10), (11, true, 5), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (17, true, 5), (18, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 10), (24, true, 10), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 6), (31, true, 3), (32, true, 6), (33, true, 20), (35, true, 10), (37, true, 10), (40, true, 10), (41, true, 10), (42, true, 5), (43, true, 5), (44, true, 10), (46, true, 5), (47, true, 6), (48, true, 3), (49, true, 6), (50, true, 10), (51, true, 1), (52, true, 11), (53, true, 5), (57, true, 10), (59, true, 10), (60, true, 10), (62, true, 10), (63, true, 5), (64, true, 10), (66, true, 10), (67, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse27_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t3_leaf55 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J229t3_sparse27)
    (cert := [(0, true, 5), (2, true, 10), (3, true, 10), (4, true, 10), (7, true, 5), (8, true, 5), (9, true, 10), (10, true, 5), (11, true, 5), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 5), (16, true, 15), (17, true, 5), (18, true, 5), (19, true, 10), (22, true, 5), (23, true, 25), (24, true, 25), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 6), (31, true, 3), (32, true, 6), (34, true, 25), (36, true, 10), (38, true, 10), (39, true, 5), (40, true, 5), (41, true, 10), (42, true, 10), (45, true, 10), (46, true, 5), (47, true, 6), (48, true, 3), (49, true, 6), (50, true, 10), (51, true, 1), (52, true, 11), (53, true, 5), (54, true, 25), (55, true, 10), (56, true, 10), (57, true, 20), (58, true, 20), (59, true, 25), (60, true, 25), (61, true, 20), (62, true, 25), (63, true, 10), (64, true, 25), (66, true, 25), (67, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse27_subset r hr


end ProofLab.Erdos1011N41
