import ProofLab.Erdos1011N41S10A5L7R1013J405T3Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩, ⟨[(492, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩, ⟨[(492, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1013J405t3_sparse12)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 10), (5, true, 5), (6, true, 10), (7, true, 5), (9, true, 5), (10, true, 10), (11, true, 5), (13, true, 5), (14, true, 10), (15, true, 5), (17, true, 10), (19, true, 10), (20, true, 10), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 3), (25, true, 6), (26, true, 6), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 5), (31, true, 5), (34, true, 10), (35, true, 10), (38, true, 10), (39, true, 5), (40, true, 5), (41, true, 3), (42, true, 6), (43, true, 6), (44, true, 1), (45, true, 11), (47, true, 10), (48, true, 5), (49, true, 5), (50, true, 5), (52, true, 10), (53, true, 5), (65, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R1013J405t3_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1013J405t3_sparse12)
    (cert := [(2, true, 5), (3, true, 5), (4, true, 5), (6, true, 10), (8, true, 5), (9, true, 10), (12, true, 10), (14, true, 10), (15, true, 5), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 5), (29, true, 3), (30, true, 6), (31, true, 6), (32, true, 10), (33, true, 10), (36, true, 5), (37, true, 5), (39, true, 5), (40, true, 5), (41, true, 3), (42, true, 6), (43, true, 6), (45, true, 10), (46, true, 1), (47, true, 11), (48, true, 5), (49, true, 10), (51, true, 5), (53, true, 10), (64, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R1013J405t3_sparse12_subset r hr


end ProofLab.Erdos1011N41
