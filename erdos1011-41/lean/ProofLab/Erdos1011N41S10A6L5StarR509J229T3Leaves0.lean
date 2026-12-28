import ProofLab.Erdos1011N41S10A6L5StarR509J229T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R509J229t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R509J229t3_sparse0)
    (cert := [(0, true, 10), (1, true, 5), (3, true, 5), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 5), (9, true, 5), (10, true, 10), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 10), (16, true, 5), (17, true, 5), (19, true, 5), (20, true, 6), (21, true, 3), (22, true, 6), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 10), (29, true, 10), (31, true, 10), (33, true, 10), (35, true, 10), (36, true, 10), (37, true, 20), (39, true, 5), (40, true, 5), (42, true, 5), (44, true, 5), (45, true, 5), (46, true, 6), (47, true, 3), (48, true, 6), (49, true, 1), (50, true, 11), (51, true, 10), (52, true, 5), (53, true, 5), (56, true, 5), (57, true, 5), (59, true, 5), (61, true, 5), (62, true, 5), (63, true, 10), (64, true, 5), (66, true, 10), (67, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 5), (74, false, 5), (75, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R509J229t3_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R509J229t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R509J229t3_sparse0)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (10, true, 10), (12, true, 5), (13, true, 5), (15, true, 10), (16, true, 5), (18, true, 5), (19, true, 5), (20, true, 6), (21, true, 3), (22, true, 6), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (28, true, 10), (30, true, 10), (32, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (38, true, 20), (39, true, 5), (40, true, 5), (41, true, 5), (43, true, 5), (45, true, 5), (46, true, 6), (47, true, 3), (48, true, 6), (49, true, 1), (50, true, 11), (51, true, 10), (52, true, 5), (54, true, 5), (55, true, 5), (58, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (63, true, 10), (64, true, 5), (65, true, 10), (66, true, 10), (67, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (72, true, 10), (75, true, 10), (77, false, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R509J229t3_sparse0_subset r hr


end ProofLab.Erdos1011N41
