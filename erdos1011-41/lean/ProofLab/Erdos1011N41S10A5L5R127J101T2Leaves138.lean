import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse138

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf276 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse138)
    (cert := [(0, true, 130), (1, true, 200), (2, true, 200), (3, true, 70), (4, true, 200), (5, true, 200), (6, true, 200), (7, true, 200), (8, true, 235), (9, true, 30), (10, true, 40), (11, true, 70), (12, true, 200), (13, true, 200), (14, true, 200), (15, true, 60), (16, true, 10), (17, true, 70), (18, true, 70), (19, true, 50), (20, true, 20), (21, true, 200), (22, true, 1400), (23, true, 35), (24, true, 35), (28, true, 200), (29, true, 200), (30, true, 70), (31, true, 200), (32, true, 35), (33, true, 165), (34, true, 200), (35, true, 70), (36, true, 70), (37, true, 70), (38, true, 70), (39, true, 200), (40, true, 200), (41, true, 200), (42, true, 70), (43, true, 70), (44, true, 70), (45, true, 70), (46, true, 400), (47, true, 70), (48, true, 200), (49, true, 200), (50, true, 200), (51, true, 26), (52, true, 26), (53, true, 26), (54, true, 61), (55, true, 26), (56, true, 61), (57, true, 226), (58, true, 200), (59, true, 60), (60, true, 10), (61, true, 20), (62, true, 50), (63, true, 70), (64, true, 10), (65, true, 60), (66, true, 70), (67, true, 70), (68, true, 30), (69, true, 200), (70, true, 200), (71, true, 200), (72, true, 200), (73, true, 200), (74, true, 200), (75, true, 200), (76, false, 1400), (77, false, 35), (78, false, 35), (80, true, 400)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse138_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf277 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse138)
    (cert := [(24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (78, false, 1), (79, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse138_subset r hr


end ProofLab.Erdos1011N41
