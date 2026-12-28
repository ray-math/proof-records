import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse56

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf112 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse56)
    (cert := [(1, true, 3), (3, true, 18), (5, true, 18), (7, true, 18), (11, true, 18), (13, true, 18), (14, true, 18), (15, true, 18), (18, true, 18), (23, true, 18), (25, true, 15), (27, true, 18), (29, true, 18), (30, true, 18), (31, true, 2), (33, true, 16), (35, true, 18), (36, true, 18), (38, true, 15), (39, true, 10), (40, true, 8), (41, true, 18), (43, true, 10), (44, true, 2), (45, true, 4), (46, true, 20), (47, true, 18), (51, true, 36), (53, true, 15), (54, true, 12), (56, true, 3), (57, true, 6), (58, true, 6), (59, true, 3), (61, true, 15), (62, true, 3), (63, true, 12), (64, true, 18), (67, true, 20), (68, true, 2), (70, true, 2), (71, true, 12), (72, true, 2), (74, true, 20), (76, true, 18), (77, true, 6), (78, true, 3), (81, true, 15), (84, true, 18), (85, true, 18), (86, true, 18), (87, true, 18), (88, true, 18), (89, true, 18), (92, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse56_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf113 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(19, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(19, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse56)
    (cert := [(0, true, 60), (2, true, 60), (4, true, 60), (5, true, 30), (6, true, 30), (8, true, 60), (9, true, 12), (10, true, 60), (11, true, 60), (12, true, 60), (14, true, 60), (15, true, 60), (16, true, 30), (17, true, 50), (18, true, 60), (19, true, 40), (20, true, 10), (21, true, 60), (22, true, 20), (23, true, 30), (24, true, 12), (25, true, 36), (26, true, 60), (28, true, 50), (32, true, 110), (34, true, 110), (37, true, 48), (39, true, 110), (41, true, 50), (42, true, 60), (43, true, 220), (47, true, 30), (48, true, 60), (49, true, 20), (50, true, 220), (52, true, 48), (54, true, 12), (55, true, 12), (56, true, 24), (58, true, 48), (60, true, 48), (62, true, 48), (64, true, 10), (65, true, 60), (66, true, 40), (69, true, 220), (73, true, 110), (75, true, 50), (76, true, 60), (78, true, 48), (79, true, 7), (80, true, 30), (81, true, 30), (82, true, 60), (83, true, 60), (84, true, 30), (93, false, 1282)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse56_subset r hr


end ProofLab.Erdos1011N41
