import ProofLab.Erdos1011N41S10A6L5StarR509J229T3Sparse24

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R509J229t3_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R509J229t3_sparse24)
    (cert := [(1, true, 5), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 10), (20, true, 5), (21, true, 5), (23, true, 5), (24, true, 6), (25, true, 3), (26, true, 6), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 5), (31, true, 10), (33, true, 10), (35, true, 10), (37, true, 10), (40, true, 10), (41, true, 10), (42, true, 20), (44, true, 5), (46, true, 5), (48, true, 5), (52, true, 5), (53, true, 5), (54, true, 6), (55, true, 3), (56, true, 6), (57, true, 1), (58, true, 11), (59, true, 10), (61, true, 5), (63, true, 5), (64, true, 5), (66, true, 5), (68, true, 5), (71, true, 5), (72, true, 5), (74, true, 5), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 10), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R509J229t3_sparse24_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R509J229t3_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R509J229t3_sparse24)
    (cert := [(0, true, 18), (2, true, 12), (3, true, 2), (4, true, 18), (5, true, 2), (6, true, 10), (7, true, 18), (8, true, 18), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 16), (13, true, 16), (15, true, 8), (16, true, 8), (18, true, 16), (19, true, 2), (20, true, 8), (21, true, 2), (22, true, 6), (23, true, 8), (24, true, 10), (25, true, 6), (26, true, 10), (27, true, 8), (28, true, 10), (29, true, 6), (30, true, 10), (32, true, 18), (34, true, 18), (36, true, 18), (38, true, 18), (39, true, 18), (41, true, 18), (43, true, 36), (45, true, 8), (47, true, 8), (49, true, 8), (50, true, 2), (51, true, 6), (53, true, 8), (54, true, 10), (55, true, 6), (56, true, 10), (58, true, 16), (59, true, 16), (60, true, 8), (62, true, 8), (65, true, 8), (67, true, 8), (69, true, 6), (70, true, 2), (71, true, 8), (72, true, 8), (73, true, 1), (74, true, 18), (75, true, 6), (77, true, 18), (78, true, 18), (79, true, 16), (80, true, 18), (81, true, 18), (82, true, 18), (83, true, 18), (84, true, 18), (85, true, 18), (86, false, 92)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R509J229t3_sparse24_subset r hr


end ProofLab.Erdos1011N41
