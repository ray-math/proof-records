import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse3)
    (cert := [(0, true, 6), (1, true, 1), (2, true, 6), (3, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (14, true, 6), (16, true, 2), (17, true, 3), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (24, true, 18), (25, true, 12), (29, true, 6), (30, true, 5), (31, true, 6), (33, true, 6), (34, true, 6), (36, true, 12), (38, true, 6), (39, true, 12), (41, true, 5), (43, true, 1), (44, true, 1), (45, true, 3), (46, true, 4), (47, true, 1), (49, true, 5), (51, true, 5), (54, true, 6), (56, true, 12), (57, true, 6), (59, true, 6), (60, true, 2), (61, true, 1), (62, true, 5), (64, true, 6), (65, true, 6), (67, false, 6), (68, true, 6), (69, true, 6), (70, true, 6), (72, true, 18), (73, false, 18), (74, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse3)
    (cert := [(1, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (23, true, 2), (26, true, 2), (27, true, 11), (28, true, 2), (29, true, 2), (30, true, 2), (32, true, 2), (33, true, 9), (35, true, 2), (37, true, 4), (38, true, 2), (40, true, 4), (42, true, 2), (43, true, 2), (48, true, 2), (50, true, 2), (52, true, 2), (53, true, 2), (55, true, 3), (56, true, 1), (58, true, 2), (59, true, 2), (60, true, 1), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, false, 9), (68, true, 2), (69, true, 2), (70, true, 2), (73, true, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse3_subset r hr


end ProofLab.Erdos1011N41
