import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse51

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf102 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse51)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 4), (9, true, 9), (10, true, 9), (11, true, 2), (12, true, 2), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 12), (18, true, 10), (19, true, 9), (20, true, 14), (21, true, 18), (22, true, 9), (23, true, 9), (24, true, 114), (25, true, 4), (26, true, 4), (27, true, 18), (28, true, 18), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 22), (33, true, 9), (35, true, 4), (36, true, 9), (37, true, 9), (38, true, 18), (39, true, 9), (40, true, 18), (41, true, 9), (42, true, 4), (43, true, 2), (44, true, 2), (45, true, 4), (46, true, 22), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 10), (51, true, 12), (52, true, 4), (53, true, 22), (54, true, 12), (55, true, 10), (56, true, 22), (57, true, 9), (58, true, 9), (59, true, 9), (60, true, 9), (64, true, 4), (65, true, 5), (66, true, 18), (67, true, 18), (68, true, 14), (69, true, 18), (70, true, 18), (71, true, 18), (72, true, 14), (73, true, 18), (74, false, 114), (81, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse51_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf103 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse51)
    (cert := [(34, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (75, false, 1), (78, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse51_subset r hr


end ProofLab.Erdos1011N41
