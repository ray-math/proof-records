import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(885, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(885, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse6)
    (cert := [(33, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (80, false, 1), (84, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse6)
    (cert := [(0, true, 9), (1, true, 9), (2, true, 9), (3, true, 9), (4, true, 9), (5, true, 9), (6, true, 9), (7, true, 9), (8, true, 1), (9, true, 18), (10, true, 1), (11, true, 18), (12, true, 9), (13, true, 9), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 6), (19, true, 4), (20, true, 9), (21, true, 15), (22, true, 3), (23, true, 1), (24, true, 18), (25, true, 72), (26, true, 18), (27, true, 78), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 19), (34, true, 18), (35, true, 1), (36, true, 6), (37, true, 9), (38, true, 21), (39, true, 9), (40, true, 9), (41, true, 1), (44, true, 1), (45, true, 9), (46, true, 3), (47, true, 7), (48, true, 18), (49, true, 21), (50, true, 12), (51, true, 3), (52, true, 12), (53, true, 21), (54, true, 3), (55, true, 3), (56, true, 3), (57, true, 18), (58, true, 36), (59, true, 9), (60, true, 9), (61, true, 1), (62, true, 1), (63, true, 19), (64, true, 1), (65, true, 7), (66, true, 9), (67, true, 3), (68, true, 1), (69, true, 19), (70, true, 19), (71, true, 1), (72, true, 8), (73, true, 9), (74, true, 8), (75, true, 9), (78, false, 72), (82, false, 1), (83, true, 18), (84, false, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse6_subset r hr


end ProofLab.Erdos1011N41
