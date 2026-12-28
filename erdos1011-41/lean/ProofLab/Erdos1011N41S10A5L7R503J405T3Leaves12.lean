import ProofLab.Erdos1011N41S10A5L7R503J405T3Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t3_sparse12)
    (cert := [(2, true, 10), (3, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 10), (21, true, 10), (22, true, 5), (23, true, 20), (25, true, 6), (26, true, 6), (27, true, 3), (28, true, 5), (29, true, 6), (30, true, 3), (31, true, 6), (32, true, 1), (33, true, 11), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (43, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (50, true, 5), (53, true, 10), (54, true, 10), (56, true, 10), (57, true, 10), (60, true, 10), (62, true, 10), (64, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R503J405t3_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t3_sparse12)
    (cert := [(0, true, 25), (1, true, 5), (2, true, 10), (5, true, 10), (6, true, 10), (7, true, 5), (8, true, 10), (9, true, 20), (10, true, 5), (11, true, 10), (12, true, 5), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 15), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 10), (21, true, 25), (22, true, 5), (24, true, 25), (25, true, 6), (26, true, 6), (27, true, 3), (28, true, 5), (29, true, 6), (30, true, 3), (31, true, 6), (32, true, 1), (33, true, 11), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 10), (39, true, 25), (40, true, 10), (42, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (48, true, 5), (49, true, 5), (50, true, 5), (51, true, 15), (52, true, 25), (53, true, 25), (54, true, 25), (55, true, 20), (56, true, 25), (57, true, 10), (60, true, 25), (62, true, 25), (64, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R503J405t3_sparse12_subset r hr


end ProofLab.Erdos1011N41
