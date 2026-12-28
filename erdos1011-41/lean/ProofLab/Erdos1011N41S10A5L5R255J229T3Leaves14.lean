import ProofLab.Erdos1011N41S10A5L5R255J229T3Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t3_sparse14)
    (cert := [(2, true, 40), (3, true, 5), (4, true, 40), (6, true, 40), (7, true, 35), (8, true, 40), (9, true, 40), (10, true, 40), (11, true, 40), (12, true, 35), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 35), (20, true, 35), (21, true, 25), (22, true, 5), (24, true, 5), (25, true, 40), (26, true, 20), (27, true, 40), (28, true, 20), (29, true, 20), (30, true, 310), (33, true, 35), (35, true, 35), (38, true, 35), (39, true, 35), (41, true, 35), (43, true, 24), (44, true, 24), (45, true, 12), (46, true, 24), (47, true, 24), (48, true, 12), (49, true, 4), (50, true, 44), (51, true, 20), (52, true, 20), (53, true, 20), (54, true, 40), (56, true, 35), (57, true, 35), (59, true, 35), (61, true, 35), (63, true, 15), (64, true, 15), (65, true, 5), (67, true, 35), (69, true, 35), (71, true, 25), (72, true, 10), (73, true, 5), (74, true, 30), (75, true, 35), (77, true, 15), (78, true, 5), (79, true, 40), (81, true, 40), (82, true, 5), (83, true, 40), (84, true, 40), (85, true, 40), (86, true, 40), (91, false, 35), (92, false, 35), (95, true, 40), (96, true, 40), (97, false, 310)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse14_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t3_sparse14)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (5, true, 20), (8, true, 20), (9, true, 20), (10, true, 20), (11, true, 20), (13, true, 15), (14, true, 10), (15, true, 10), (16, true, 10), (18, true, 15), (19, true, 15), (21, true, 5), (22, true, 5), (23, true, 5), (25, true, 20), (26, true, 10), (27, true, 20), (28, true, 10), (29, true, 10), (31, true, 20), (32, true, 130), (34, true, 15), (36, true, 15), (37, true, 15), (40, true, 15), (42, true, 15), (43, true, 12), (44, true, 12), (45, true, 6), (46, true, 12), (47, true, 12), (48, true, 6), (49, true, 2), (50, true, 22), (51, true, 10), (52, true, 10), (53, true, 10), (54, true, 20), (55, true, 15), (58, true, 15), (60, true, 15), (62, true, 15), (63, true, 10), (65, true, 5), (66, true, 10), (68, true, 5), (70, true, 15), (72, true, 15), (74, true, 15), (76, true, 15), (77, true, 5), (78, true, 5), (80, true, 20), (81, true, 20), (82, true, 20), (83, true, 20), (84, true, 20), (85, true, 5), (91, false, 15), (92, false, 15), (95, true, 20), (96, true, 20), (97, true, 20), (99, false, 130)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse14_subset r hr


end ProofLab.Erdos1011N41
