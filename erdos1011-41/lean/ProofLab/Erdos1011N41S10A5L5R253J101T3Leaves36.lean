import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse36

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf72 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse36)
    (cert := [(2, true, 2), (3, true, 2), (4, true, 2), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 2), (9, true, 2), (10, true, 1), (13, true, 1), (15, true, 1), (21, true, 2), (23, true, 1), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 1), (40, true, 1), (46, true, 2), (48, true, 1), (51, true, 1), (52, true, 1), (53, true, 2), (54, true, 1), (55, true, 2), (56, true, 1), (61, true, 2), (66, true, 2), (69, true, 2), (72, true, 2), (73, true, 2), (76, true, 1), (77, true, 1), (79, true, 2), (81, true, 1), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (88, false, 2), (92, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse36_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf73 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse36)
    (cert := [(0, true, 8), (1, true, 10), (2, true, 10), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 10), (9, true, 10), (10, true, 5), (11, true, 2), (12, true, 5), (14, true, 5), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 6), (22, true, 6), (23, true, 5), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (36, true, 40), (38, true, 5), (39, true, 5), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 6), (47, true, 6), (49, true, 5), (50, true, 2), (51, true, 5), (52, true, 10), (53, true, 5), (54, true, 5), (56, true, 10), (57, true, 5), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 12), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 12), (67, true, 2), (68, true, 12), (70, true, 4), (71, true, 8), (73, true, 8), (74, true, 2), (75, true, 2), (76, true, 5), (78, true, 10), (79, true, 5), (80, true, 2), (81, true, 3), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (86, true, 10), (87, true, 10), (88, false, 40), (91, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse36_subset r hr


end ProofLab.Erdos1011N41
