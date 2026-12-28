import ProofLab.Erdos1011N41S10A5L5R253J101T5Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t5_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t5_sparse6)
    (cert := [(0, true, 10), (1, true, 5), (3, true, 4), (4, true, 1), (6, true, 5), (7, true, 10), (8, true, 1), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 9), (13, true, 10), (14, true, 6), (16, true, 5), (17, true, 5), (19, true, 4), (20, true, 2), (22, true, 6), (24, true, 6), (26, true, 6), (28, true, 2), (29, true, 4), (31, true, 6), (33, true, 10), (35, true, 5), (36, true, 12), (37, true, 94), (38, true, 5), (39, true, 5), (40, true, 34), (41, true, 6), (42, true, 10), (43, true, 6), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 16), (49, true, 5), (54, true, 6), (56, true, 5), (57, true, 10), (58, true, 5), (60, true, 5), (62, true, 5), (63, true, 10), (64, true, 6), (66, true, 6), (67, true, 6), (68, true, 16), (69, true, 6), (70, true, 6), (71, true, 6), (72, true, 16), (73, true, 6), (74, true, 16), (77, true, 4), (78, true, 4), (79, true, 8), (80, true, 16), (81, true, 5), (82, true, 5), (83, true, 5), (84, true, 5), (85, true, 1), (86, true, 4), (87, true, 10), (88, true, 10), (89, true, 10), (90, true, 10), (91, true, 9), (93, false, 12), (102, false, 94), (103, false, 34), (105, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t5_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t5_sparse6)
    (cert := [(1, true, 10), (2, true, 10), (5, true, 10), (7, true, 10), (8, true, 10), (10, true, 10), (11, true, 10), (13, true, 10), (15, true, 6), (16, true, 5), (18, true, 5), (20, true, 4), (21, true, 2), (23, true, 6), (24, true, 2), (25, true, 4), (26, true, 4), (27, true, 2), (28, true, 6), (30, true, 10), (32, true, 6), (34, true, 5), (37, true, 74), (38, true, 5), (39, true, 5), (40, true, 46), (41, true, 6), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 16), (49, true, 5), (50, true, 10), (51, true, 5), (52, true, 5), (53, true, 4), (54, true, 2), (55, true, 5), (57, true, 5), (59, true, 10), (61, true, 5), (62, true, 10), (63, true, 5), (64, true, 6), (65, true, 6), (67, true, 6), (68, true, 16), (69, true, 6), (70, true, 6), (71, true, 6), (72, true, 16), (73, true, 6), (75, true, 12), (76, true, 4), (78, true, 2), (79, true, 14), (80, true, 16), (81, true, 5), (82, true, 5), (83, true, 10), (85, true, 1), (86, true, 4), (87, true, 10), (88, true, 10), (89, true, 10), (90, true, 4), (91, true, 10), (102, false, 74), (103, false, 46), (104, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse6_subset r hr


end ProofLab.Erdos1011N41
