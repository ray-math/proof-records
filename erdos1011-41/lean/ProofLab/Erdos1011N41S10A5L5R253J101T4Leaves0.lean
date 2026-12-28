import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse0)
    (cert := [(1, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 12), (9, true, 8), (10, true, 10), (11, true, 18), (13, true, 6), (15, true, 6), (16, true, 6), (17, true, 4), (18, true, 14), (20, true, 66), (21, true, 18), (23, true, 18), (26, true, 18), (27, true, 18), (29, true, 8), (30, true, 10), (31, true, 22), (32, true, 12), (33, true, 2), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 36), (39, true, 18), (40, true, 18), (41, true, 18), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 6), (48, true, 6), (49, true, 12), (50, true, 6), (52, true, 4), (53, true, 10), (54, true, 22), (56, true, 16), (58, true, 22), (59, true, 12), (60, true, 18), (61, true, 9), (62, true, 6), (63, true, 6), (64, true, 6), (65, true, 6), (66, false, 66), (67, false, 12), (69, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse0)
    (cert := [(0, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 12), (9, true, 6), (10, true, 12), (12, true, 18), (13, true, 6), (14, true, 6), (16, true, 6), (18, true, 16), (19, true, 2), (20, true, 66), (22, true, 18), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 18), (28, true, 18), (30, true, 18), (31, true, 22), (32, true, 10), (33, true, 4), (34, true, 18), (38, true, 36), (39, true, 18), (40, true, 18), (41, true, 18), (42, true, 6), (43, true, 6), (44, true, 6), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 18), (51, true, 22), (52, true, 4), (53, true, 2), (54, true, 4), (55, true, 4), (56, true, 16), (57, true, 12), (58, true, 22), (60, true, 18), (61, true, 9), (62, true, 6), (63, true, 6), (64, true, 6), (66, false, 66), (67, false, 12), (71, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse0_subset r hr


end ProofLab.Erdos1011N41
