import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse47

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf94 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(901, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(901, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse47)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 5), (4, true, 5), (5, true, 10), (6, true, 5), (7, true, 10), (8, true, 5), (10, true, 10), (11, true, 10), (12, true, 5), (13, true, 2), (14, true, 5), (16, true, 5), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 4), (23, true, 8), (24, true, 5), (32, true, 5), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 5), (38, true, 10), (39, true, 48), (40, true, 5), (41, true, 5), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 12), (49, true, 5), (50, true, 2), (51, true, 5), (52, true, 5), (53, true, 10), (54, true, 5), (56, true, 10), (58, true, 5), (59, true, 2), (60, true, 2), (61, true, 12), (62, true, 2), (63, true, 2), (64, true, 2), (66, true, 12), (67, true, 2), (68, true, 4), (69, true, 8), (70, true, 8), (71, true, 4), (73, true, 12), (74, true, 5), (77, true, 5), (78, true, 5), (79, true, 5), (80, true, 2), (81, true, 3), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 8), (86, true, 10), (88, true, 10), (89, false, 48), (91, false, 2), (93, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse47_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf95 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(901, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(901, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse47)
    (cert := [(1, true, 2), (2, true, 2), (5, true, 2), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 2), (11, true, 2), (12, true, 1), (15, true, 1), (16, true, 1), (22, true, 2), (24, true, 1), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (38, true, 2), (39, true, 4), (40, true, 1), (41, true, 1), (47, true, 2), (48, true, 1), (51, true, 1), (52, true, 1), (53, true, 2), (55, true, 1), (56, true, 2), (57, true, 1), (61, true, 2), (65, true, 2), (68, true, 2), (72, true, 2), (73, true, 2), (75, true, 1), (76, true, 1), (78, true, 2), (81, true, 1), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (89, false, 4), (92, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse47_subset r hr


end ProofLab.Erdos1011N41
