import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse57

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf114 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(19, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(19, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse57)
    (cert := [(0, true, 36), (1, true, 18), (4, true, 36), (5, true, 18), (6, true, 18), (7, true, 36), (8, true, 24), (10, true, 36), (11, true, 36), (12, true, 36), (13, true, 36), (14, true, 36), (15, true, 18), (16, true, 36), (17, true, 4), (18, true, 20), (19, true, 12), (20, true, 12), (21, true, 6), (22, true, 12), (23, true, 28), (24, true, 8), (27, true, 36), (28, true, 36), (30, true, 36), (31, true, 30), (32, true, 36), (33, true, 36), (38, true, 72), (40, true, 36), (41, true, 28), (42, true, 4), (43, true, 40), (44, true, 30), (45, true, 24), (46, true, 6), (47, true, 24), (49, true, 6), (50, true, 12), (51, true, 18), (54, true, 30), (56, true, 32), (57, true, 4), (58, true, 12), (59, true, 20), (60, true, 40), (65, true, 36), (66, true, 4), (67, true, 40), (68, true, 15), (70, true, 3), (71, true, 18), (73, true, 12), (74, true, 36), (75, true, 18), (76, true, 36), (79, true, 36), (85, false, 216)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse57_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf115 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(19, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(19, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse57)
    (cert := [(2, true, 18), (3, true, 18), (8, true, 3), (9, true, 18), (10, true, 18), (13, true, 18), (14, true, 18), (15, true, 18), (16, true, 18), (19, true, 18), (20, true, 3), (22, true, 12), (23, true, 18), (25, true, 18), (26, true, 18), (27, true, 18), (29, true, 18), (30, true, 18), (31, true, 15), (32, true, 18), (33, true, 2), (34, true, 16), (35, true, 20), (36, true, 10), (37, true, 2), (39, true, 4), (40, true, 18), (42, true, 36), (44, true, 15), (45, true, 15), (48, true, 15), (50, true, 15), (52, true, 3), (53, true, 6), (54, true, 3), (55, true, 3), (56, true, 18), (58, true, 2), (59, true, 10), (60, true, 20), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 20), (67, true, 18), (68, true, 6), (69, true, 3), (71, true, 18), (72, true, 18), (73, true, 15), (77, true, 18), (78, true, 18), (79, true, 18), (80, true, 18), (86, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse57_subset r hr


end ProofLab.Erdos1011N41
