import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse7)
    (cert := [(0, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 4), (11, true, 2), (12, true, 1), (13, true, 5), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 21), (22, true, 6), (23, true, 6), (25, true, 24), (26, true, 6), (27, true, 3), (28, true, 6), (32, true, 6), (34, true, 7), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 2), (39, true, 3), (40, true, 3), (42, true, 6), (44, true, 6), (45, true, 7), (46, true, 5), (47, true, 4), (48, true, 7), (49, true, 2), (50, true, 1), (51, true, 6), (53, true, 12), (54, true, 3), (55, true, 3), (57, true, 6), (59, true, 3), (60, true, 3), (62, true, 6), (63, true, 3), (64, true, 3), (65, true, 3), (66, true, 3), (67, true, 3), (68, true, 3), (71, false, 24), (76, true, 6), (77, true, 3), (78, false, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse7)
    (cert := [(0, true, 12), (1, true, 10), (2, true, 12), (3, true, 12), (4, true, 2), (5, true, 10), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 2), (10, true, 10), (11, true, 4), (13, true, 8), (14, true, 6), (15, true, 2), (16, true, 12), (17, true, 14), (20, true, 44), (21, true, 2), (22, true, 12), (23, true, 12), (24, true, 2), (25, true, 36), (26, true, 14), (27, true, 12), (29, true, 14), (30, true, 32), (31, true, 2), (32, true, 12), (33, true, 2), (34, true, 10), (38, true, 18), (39, true, 12), (40, true, 12), (41, true, 14), (43, true, 6), (44, true, 8), (46, true, 28), (48, true, 12), (50, true, 2), (51, true, 14), (52, true, 10), (53, true, 18), (54, true, 12), (55, true, 2), (56, true, 2), (58, true, 12), (59, true, 12), (60, true, 2), (61, true, 14), (63, true, 14), (65, true, 7), (66, true, 12), (67, true, 2), (68, true, 12), (71, false, 36), (73, false, 32), (74, false, 2), (76, true, 24), (77, true, 12), (78, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse7_subset r hr


end ProofLab.Erdos1011N41
