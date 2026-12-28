import ProofLab.Erdos1011N41S10A5L5R253J229T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 3 ++ [⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 3 ++ [⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t3_sparse3)
    (cert := [(15, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (75, false, 1), (76, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J229t3_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 3 ++ [⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 3 ++ [⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t3_sparse3)
    (cert := [(0, true, 5), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 7), (8, true, 12), (9, true, 8), (10, true, 20), (11, true, 6), (12, true, 1), (13, true, 7), (14, true, 7), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 7), (20, true, 1), (21, true, 6), (25, true, 7), (26, true, 12), (27, true, 8), (28, true, 4), (29, true, 16), (30, true, 7), (31, true, 7), (32, true, 1), (33, true, 6), (34, true, 7), (35, true, 7), (36, true, 7), (37, true, 20), (38, true, 4), (39, true, 16), (40, true, 24), (41, true, 4), (42, true, 20), (43, true, 16), (44, true, 24), (45, true, 1), (46, true, 6), (47, true, 5), (48, true, 2), (49, true, 7), (50, true, 7), (51, true, 3), (52, true, 4), (53, true, 1), (54, true, 6), (55, true, 7), (56, true, 7), (57, true, 7), (58, true, 7), (59, true, 7), (60, true, 7), (61, true, 7), (62, true, 7), (63, true, 3), (64, true, 15), (65, true, 20), (66, true, 13), (67, true, 20), (68, true, 20), (69, true, 20), (70, true, 20), (71, true, 20), (72, true, 20), (75, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J229t3_sparse3_subset r hr


end ProofLab.Erdos1011N41
