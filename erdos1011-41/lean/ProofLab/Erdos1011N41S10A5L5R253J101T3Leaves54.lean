import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse54

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf108 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse54)
    (cert := [(1, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 6), (14, true, 6), (15, true, 6), (17, true, 5), (18, true, 1), (19, true, 3), (20, true, 3), (21, true, 1), (22, true, 5), (24, true, 6), (25, true, 3), (26, true, 3), (27, true, 6), (29, true, 2), (30, true, 4), (32, true, 7), (33, true, 5), (34, true, 3), (35, true, 3), (36, true, 12), (37, true, 3), (39, true, 3), (40, true, 6), (42, true, 6), (45, true, 3), (46, true, 3), (47, true, 3), (48, true, 3), (49, true, 6), (51, true, 2), (52, true, 7), (53, true, 3), (54, true, 4), (55, true, 1), (56, true, 2), (58, true, 7), (59, true, 3), (60, true, 3), (61, true, 3), (62, true, 3), (65, true, 3), (66, true, 3), (67, true, 3), (68, true, 3), (69, true, 3), (71, false, 24), (72, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse54_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf109 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse54)
    (cert := [(0, true, 3), (2, true, 3), (3, true, 3), (5, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (12, true, 2), (13, true, 4), (14, true, 6), (16, true, 6), (17, true, 5), (18, true, 1), (19, true, 3), (20, true, 3), (22, true, 1), (23, true, 5), (24, true, 6), (25, true, 3), (26, true, 3), (28, true, 6), (30, true, 6), (31, true, 7), (32, true, 3), (33, true, 2), (34, true, 3), (35, true, 3), (36, true, 12), (38, true, 6), (41, true, 6), (43, true, 3), (44, true, 3), (45, true, 3), (46, true, 3), (47, true, 6), (49, true, 6), (50, true, 7), (51, true, 3), (52, true, 1), (53, true, 1), (54, true, 4), (57, true, 3), (58, true, 7), (59, true, 3), (60, true, 3), (61, true, 3), (63, true, 3), (64, true, 3), (66, true, 3), (68, true, 3), (69, true, 3), (71, false, 24), (72, true, 3), (73, false, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse54_subset r hr


end ProofLab.Erdos1011N41
