import ProofLab.Erdos1011N41S10A6L5StarR511J229T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t2_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (10, true, 10), (11, true, 10), (13, true, 10), (15, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (24, true, 10), (26, true, 10), (28, true, 10), (30, true, 10), (31, true, 20), (33, true, 10), (35, true, 10), (36, true, 10), (37, true, 6), (38, true, 4), (40, true, 6), (41, true, 4), (42, true, 4), (43, true, 4), (45, true, 8), (46, true, 2), (47, true, 8), (49, true, 2), (52, true, 8), (53, true, 2), (54, true, 10), (56, true, 10), (59, true, 10), (60, true, 10), (63, true, 10), (64, true, 5), (65, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 10), (74, false, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R511J229t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t2_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (12, true, 10), (14, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (23, true, 10), (25, true, 10), (27, true, 10), (29, true, 10), (30, true, 10), (32, true, 20), (33, true, 10), (34, true, 10), (36, true, 10), (37, true, 2), (38, true, 4), (39, true, 4), (40, true, 10), (44, true, 10), (47, true, 6), (48, true, 4), (50, true, 4), (51, true, 4), (52, true, 2), (53, true, 8), (55, true, 10), (57, true, 10), (58, true, 10), (61, true, 10), (62, true, 10), (64, true, 5), (65, true, 10), (66, true, 10), (67, true, 10), (69, true, 10), (70, true, 10), (72, true, 10), (74, true, 10), (76, false, 20), (77, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R511J229t2_sparse0_subset r hr


end ProofLab.Erdos1011N41
