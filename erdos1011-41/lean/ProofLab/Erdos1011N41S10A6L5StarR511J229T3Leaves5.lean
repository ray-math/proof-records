import ProofLab.Erdos1011N41S10A6L5StarR511J229T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t3_sparse5)
    (cert := [(0, true, 18), (2, true, 12), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 8), (11, true, 10), (12, true, 6), (13, true, 2), (18, true, 18), (19, true, 18), (21, true, 6), (22, true, 16), (23, true, 16), (24, true, 14), (26, true, 16), (27, true, 14), (31, true, 4), (32, true, 4), (33, true, 8), (35, true, 8), (38, true, 8), (40, true, 8), (41, true, 6), (42, true, 10), (43, true, 10), (45, true, 6), (47, true, 6), (48, true, 16), (49, true, 14), (50, true, 10), (51, true, 2), (52, true, 2), (53, true, 4), (54, true, 2), (55, true, 8), (57, true, 14), (60, true, 4), (61, true, 4), (62, true, 4), (63, true, 2), (64, true, 6), (66, true, 6), (68, true, 6), (70, true, 6), (72, true, 6), (75, true, 6), (76, true, 1), (77, true, 2), (78, true, 18), (79, true, 18), (80, true, 18), (82, true, 18), (83, true, 18), (84, true, 16), (85, true, 18), (89, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t3_sparse5)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 10), (3, true, 30), (5, true, 30), (6, true, 30), (7, true, 10), (8, true, 30), (9, true, 30), (10, true, 30), (12, true, 20), (14, true, 110), (15, true, 30), (16, true, 30), (17, true, 30), (20, true, 20), (22, true, 30), (23, true, 30), (25, true, 30), (26, true, 30), (27, true, 18), (28, true, 6), (29, true, 6), (30, true, 90), (32, true, 20), (34, true, 20), (35, true, 10), (36, true, 10), (37, true, 20), (39, true, 20), (43, true, 40), (44, true, 10), (45, true, 20), (46, true, 20), (48, true, 30), (49, true, 30), (51, true, 30), (56, true, 30), (57, true, 24), (58, true, 6), (59, true, 6), (60, true, 18), (61, true, 6), (62, true, 12), (64, true, 10), (65, true, 10), (67, true, 20), (68, true, 10), (69, true, 10), (71, true, 20), (73, true, 20), (74, true, 5), (75, true, 10), (79, true, 30), (80, true, 30), (81, true, 30), (82, true, 30), (83, true, 30), (84, true, 30), (85, true, 30), (86, false, 90), (88, true, 200)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse5_subset r hr


end ProofLab.Erdos1011N41
