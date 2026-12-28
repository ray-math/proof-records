import ProofLab.Erdos1011N41S10A5L7R511J405T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R511J405t2_sparse7)
    (cert := [(0, true, 15), (2, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (9, true, 10), (10, true, 15), (12, true, 10), (13, true, 10), (14, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 15), (20, true, 5), (22, true, 5), (23, true, 25), (24, true, 10), (25, true, 10), (26, true, 10), (28, true, 10), (29, true, 6), (30, true, 4), (32, true, 10), (34, true, 1), (36, true, 5), (37, true, 1), (38, true, 4), (39, true, 1), (40, true, 10), (41, true, 10), (42, true, 7), (43, true, 3), (44, true, 3), (45, true, 4), (46, true, 3), (47, true, 6), (49, true, 25), (50, true, 10), (51, true, 5), (52, true, 5), (53, true, 25), (54, true, 10), (56, true, 10), (58, true, 10), (61, true, 5), (62, true, 25), (63, true, 15), (64, true, 25), (65, true, 25), (67, true, 15), (68, true, 25), (69, true, 20), (80, true, 25), (82, true, 25), (84, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R511J405t2_sparse7)
    (cert := [(0, true, 15), (1, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (8, true, 10), (10, true, 25), (11, true, 10), (13, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 15), (21, true, 10), (23, true, 25), (24, true, 10), (25, true, 10), (26, true, 6), (27, true, 4), (28, true, 10), (29, true, 10), (31, true, 25), (32, true, 6), (33, true, 4), (35, true, 6), (37, true, 4), (40, true, 10), (41, true, 10), (42, true, 10), (44, true, 4), (45, true, 2), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 25), (50, true, 10), (52, true, 10), (55, true, 10), (57, true, 10), (59, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (63, true, 25), (64, true, 15), (65, true, 5), (66, true, 25), (67, true, 25), (68, true, 5), (69, true, 25), (70, true, 10), (80, true, 25), (82, true, 25), (83, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse7_subset r hr


end ProofLab.Erdos1011N41
