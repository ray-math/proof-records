import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse4)
    (cert := [(0, true, 6), (2, true, 3), (4, true, 6), (5, true, 3), (6, true, 6), (7, true, 1), (8, true, 3), (9, true, 3), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (17, true, 6), (19, true, 6), (21, true, 5), (23, true, 6), (25, true, 6), (27, true, 6), (28, true, 6), (29, true, 24), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 5), (38, true, 6), (39, true, 12), (41, true, 6), (42, true, 6), (43, true, 6), (45, true, 6), (48, true, 12), (49, true, 3), (51, true, 2), (53, true, 1), (54, true, 4), (55, true, 3), (57, true, 2), (58, true, 5), (61, true, 4), (62, true, 1), (63, true, 6), (66, true, 12), (67, true, 6), (69, true, 6), (70, true, 2), (71, true, 1), (72, true, 6), (73, true, 3), (74, true, 5), (75, true, 3), (76, true, 6), (78, false, 12), (79, true, 6), (80, true, 6), (82, true, 18), (83, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse4)
    (cert := [(1, true, 30), (2, true, 30), (3, true, 60), (5, true, 30), (6, true, 60), (9, true, 30), (10, true, 12), (11, true, 60), (12, true, 60), (13, true, 60), (15, true, 60), (16, true, 10), (17, true, 30), (18, true, 40), (19, true, 60), (20, true, 10), (22, true, 48), (23, true, 20), (24, true, 50), (25, true, 60), (26, true, 722), (27, true, 60), (28, true, 70), (30, true, 60), (31, true, 70), (33, true, 60), (34, true, 60), (35, true, 60), (36, true, 48), (37, true, 70), (40, true, 20), (41, true, 50), (43, true, 140), (44, true, 60), (46, true, 10), (47, true, 140), (50, true, 48), (52, true, 36), (54, true, 12), (55, true, 24), (56, true, 24), (58, true, 30), (59, true, 18), (60, true, 12), (61, true, 36), (63, true, 10), (64, true, 60), (65, true, 140), (67, true, 70), (68, true, 70), (70, true, 13), (71, true, 22), (72, true, 30), (73, true, 30), (74, true, 60), (75, true, 60), (76, true, 60), (77, true, 60), (79, true, 60), (80, true, 60), (82, true, 180), (83, true, 60), (84, false, 722)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse4_subset r hr


end ProofLab.Erdos1011N41
