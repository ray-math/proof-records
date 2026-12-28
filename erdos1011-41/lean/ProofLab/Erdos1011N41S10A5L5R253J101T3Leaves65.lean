import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse65

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf130 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse65)
    (cert := [(2, true, 1), (4, true, 1), (5, true, 2), (6, true, 1), (7, true, 2), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (14, true, 1), (15, true, 1), (17, true, 2), (19, true, 1), (21, true, 2), (22, true, 2), (23, true, 1), (24, true, 1), (26, true, 2), (27, true, 2), (28, true, 1), (30, true, 1), (33, true, 1), (34, true, 2), (35, true, 1), (36, true, 2), (37, true, 1), (39, true, 2), (41, true, 2), (42, true, 2), (43, true, 1), (44, true, 1), (45, true, 2), (47, true, 1), (50, true, 1), (51, true, 2), (52, true, 1), (53, true, 1), (54, true, 1), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse65_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf131 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse65)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 1), (4, true, 1), (6, true, 1), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 1), (16, true, 1), (18, true, 2), (20, true, 1), (21, true, 2), (22, true, 2), (23, true, 1), (25, true, 1), (26, true, 2), (27, true, 2), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (35, true, 1), (36, true, 1), (38, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (46, true, 2), (47, true, 1), (48, true, 1), (49, true, 1), (51, true, 1), (52, true, 1), (53, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (67, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse65_subset r hr


end ProofLab.Erdos1011N41
