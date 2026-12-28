import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse5)
    (cert := [(0, true, 1), (2, true, 1), (3, true, 2), (4, true, 1), (6, true, 2), (8, true, 1), (9, true, 2), (10, true, 2), (12, true, 2), (14, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (24, true, 12), (25, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (33, true, 2), (35, true, 2), (36, true, 10), (37, true, 2), (40, true, 4), (41, true, 2), (45, true, 4), (50, true, 2), (52, true, 2), (56, true, 2), (57, true, 1), (58, true, 1), (59, true, 2), (61, true, 2), (63, true, 4), (66, true, 2), (68, true, 2), (69, true, 1), (71, true, 1), (72, true, 1), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, false, 10), (78, true, 2), (79, true, 2), (81, true, 4), (82, true, 2), (83, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse5)
    (cert := [(0, true, 5), (1, true, 30), (3, true, 30), (5, true, 30), (7, true, 30), (9, true, 30), (11, true, 30), (12, true, 30), (13, true, 30), (15, true, 30), (16, true, 30), (17, true, 30), (18, true, 6), (19, true, 24), (20, true, 25), (22, true, 30), (26, true, 30), (29, true, 30), (32, true, 25), (34, true, 240), (35, true, 30), (37, true, 30), (38, true, 30), (39, true, 30), (42, true, 30), (43, true, 6), (44, true, 6), (46, true, 36), (47, true, 12), (48, true, 6), (49, true, 6), (50, true, 20), (51, true, 5), (52, true, 15), (53, true, 10), (54, true, 15), (55, true, 10), (57, true, 25), (59, true, 20), (60, true, 5), (62, true, 30), (64, true, 60), (65, true, 30), (67, true, 30), (69, true, 10), (70, true, 5), (71, true, 25), (73, true, 30), (74, true, 30), (75, true, 30), (76, true, 30), (78, false, 240)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse5_subset r hr


end ProofLab.Erdos1011N41
