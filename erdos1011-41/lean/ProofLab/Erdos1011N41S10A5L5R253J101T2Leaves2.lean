import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse2)
    (cert := [(0, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 1), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (17, true, 6), (19, true, 6), (20, true, 5), (23, true, 6), (25, true, 6), (26, true, 6), (28, true, 6), (30, true, 36), (33, true, 6), (34, true, 6), (35, true, 5), (36, true, 6), (37, true, 14), (39, true, 6), (40, true, 8), (41, true, 2), (43, true, 2), (45, true, 6), (49, true, 12), (50, true, 3), (51, true, 2), (53, true, 1), (54, true, 4), (55, true, 3), (57, true, 2), (59, true, 5), (61, true, 4), (62, true, 1), (63, true, 6), (67, true, 12), (68, true, 6), (72, true, 6), (73, true, 2), (74, true, 1), (75, true, 6), (76, true, 6), (77, true, 5), (79, false, 14), (80, true, 6), (81, true, 6), (82, true, 6), (84, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse2)
    (cert := [(0, true, 12), (1, true, 2), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (15, true, 12), (16, true, 6), (17, true, 6), (18, true, 12), (19, true, 18), (21, true, 4), (22, true, 6), (23, true, 6), (24, true, 12), (25, true, 12), (26, true, 12), (27, true, 78), (29, true, 18), (31, true, 57), (32, true, 45), (34, true, 12), (35, true, 10), (36, true, 18), (38, true, 18), (42, true, 36), (44, true, 12), (46, true, 6), (47, true, 33), (48, true, 3), (50, true, 10), (52, true, 2), (53, true, 2), (54, true, 6), (56, true, 8), (58, true, 2), (59, true, 10), (60, true, 10), (64, true, 12), (65, true, 6), (66, true, 36), (69, true, 18), (70, true, 6), (71, true, 12), (73, true, 1), (74, true, 8), (75, true, 10), (77, true, 12), (78, true, 12), (80, true, 12), (81, true, 12), (82, true, 12), (84, true, 57), (85, false, 63), (86, false, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
