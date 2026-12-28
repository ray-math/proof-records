import ProofLab.Erdos1011N41S10A6L5StarR511J229T2Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t2_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t2_sparse18)
    (cert := [(0, true, 18), (1, true, 18), (3, true, 2), (4, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 2), (12, true, 18), (13, true, 18), (15, true, 18), (17, true, 14), (18, true, 2), (19, true, 16), (20, true, 16), (21, true, 14), (22, true, 16), (23, true, 14), (24, true, 18), (26, true, 18), (28, true, 18), (30, true, 18), (32, true, 18), (33, true, 36), (35, true, 16), (37, true, 16), (38, true, 16), (39, true, 14), (42, true, 12), (43, true, 2), (44, true, 4), (46, true, 2), (47, true, 6), (48, true, 2), (49, true, 12), (50, true, 2), (51, true, 4), (52, true, 4), (53, true, 6), (54, true, 16), (58, true, 4), (59, true, 12), (62, true, 16), (63, true, 16), (66, true, 16), (67, true, 7), (68, true, 2), (69, true, 18), (70, true, 18), (73, true, 18), (74, true, 18), (75, true, 18), (76, true, 18), (77, true, 16), (78, true, 18), (79, false, 134)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R511J229t2_sparse18_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t2_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t2_sparse18)
    (cert := [(0, true, 16), (2, true, 2), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (11, true, 18), (14, true, 18), (16, true, 18), (17, true, 2), (18, true, 14), (19, true, 16), (20, true, 16), (21, true, 14), (22, true, 16), (23, true, 14), (25, true, 18), (27, true, 18), (29, true, 18), (31, true, 18), (32, true, 18), (34, true, 36), (35, true, 16), (36, true, 16), (38, true, 16), (39, true, 10), (40, true, 2), (41, true, 2), (42, true, 12), (43, true, 2), (44, true, 4), (45, true, 4), (47, true, 6), (49, true, 12), (50, true, 2), (51, true, 4), (52, true, 4), (53, true, 6), (55, true, 4), (56, true, 10), (57, true, 2), (60, true, 16), (61, true, 16), (64, true, 16), (65, true, 16), (67, true, 7), (68, true, 2), (69, true, 18), (70, true, 18), (71, true, 18), (72, true, 18), (74, true, 18), (75, true, 18), (77, true, 18), (78, true, 18), (79, true, 18), (82, false, 148)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R511J229t2_sparse18_subset r hr


end ProofLab.Erdos1011N41
