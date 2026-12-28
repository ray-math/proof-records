import ProofLab.Erdos1011N41S10A5L5R255J229T3Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t3_sparse16)
    (cert := [(0, true, 500), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 430), (10, true, 50), (11, true, 35), (12, true, 35), (13, true, 35), (14, true, 10), (15, true, 40), (16, true, 50), (23, true, 10), (24, true, 20), (25, true, 20), (26, true, 500), (27, true, 35), (28, true, 500), (29, true, 35), (30, true, 35), (31, true, 450), (32, true, 500), (33, true, 50), (34, true, 50), (35, true, 50), (36, true, 50), (37, true, 50), (38, true, 42), (39, true, 42), (40, true, 21), (41, true, 42), (42, true, 42), (43, true, 21), (44, true, 7), (45, true, 77), (46, true, 35), (47, true, 35), (48, true, 35), (49, true, 70), (50, true, 50), (51, true, 20), (52, true, 30), (53, true, 50), (54, true, 50), (55, true, 50), (56, true, 50), (57, true, 50), (58, true, 50), (59, true, 50), (60, true, 50), (61, true, 15), (62, true, 20), (63, true, 430), (64, true, 430), (65, true, 430), (66, true, 500), (67, true, 500), (68, true, 500), (69, true, 500), (70, true, 500), (71, true, 450), (76, false, 50), (77, false, 50), (80, true, 500), (81, true, 500), (83, true, 450), (84, true, 500)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse16_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t3_sparse16)
    (cert := [(17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (71, true, 1), (74, false, 1), (79, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse16_subset r hr


end ProofLab.Erdos1011N41
