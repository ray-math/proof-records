import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse6)
    (cert := [(3, true, 15), (4, true, 12), (5, true, 3), (6, true, 15), (8, true, 3), (9, true, 12), (10, true, 15), (11, true, 15), (14, true, 15), (15, true, 3), (16, true, 30), (17, true, 15), (18, true, 15), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 12), (25, true, 9), (26, true, 12), (27, true, 20), (28, true, 5), (29, true, 5), (30, true, 102), (31, true, 30), (33, true, 120), (35, true, 30), (36, true, 63), (37, true, 3), (38, true, 3), (40, true, 3), (42, true, 3), (43, true, 3), (44, true, 33), (45, true, 15), (46, true, 15), (47, true, 3), (48, true, 30), (49, true, 20), (50, true, 5), (51, true, 35), (52, true, 30), (55, true, 60), (56, true, 3), (57, true, 3), (58, true, 3), (59, true, 33), (60, true, 15), (61, true, 15), (62, true, 3), (63, true, 3), (64, true, 3), (65, true, 33), (66, true, 3), (67, true, 9), (68, true, 24), (69, true, 12), (70, true, 6), (71, true, 15), (72, true, 33), (73, true, 30), (74, true, 5), (76, true, 20), (77, true, 35), (78, true, 20), (79, true, 5), (80, true, 10), (81, true, 35), (82, true, 15), (83, true, 15), (84, true, 3), (85, true, 12), (88, true, 3), (89, true, 12), (90, true, 12), (92, true, 15), (93, true, 15), (103, false, 102), (104, false, 63), (108, true, 30), (109, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse6)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (6, true, 10), (7, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (15, true, 4), (16, true, 5), (18, true, 5), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 6), (25, true, 2), (26, true, 6), (28, true, 5), (30, true, 56), (32, true, 5), (34, true, 10), (35, true, 5), (36, true, 44), (37, true, 4), (38, true, 4), (39, true, 10), (40, true, 4), (41, true, 2), (42, true, 2), (43, true, 4), (44, true, 14), (45, true, 5), (47, true, 4), (48, true, 5), (50, true, 5), (51, true, 10), (52, true, 5), (53, true, 10), (54, true, 5), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 14), (60, true, 10), (61, true, 20), (62, true, 4), (63, true, 4), (64, true, 4), (65, true, 14), (66, true, 4), (67, true, 2), (68, true, 12), (69, true, 4), (71, true, 10), (72, true, 14), (73, true, 5), (75, true, 5), (77, true, 10), (86, true, 4), (87, true, 1), (88, true, 10), (89, true, 10), (90, true, 10), (91, true, 6), (92, true, 10), (93, true, 10), (103, false, 56), (104, false, 44), (107, false, 10), (108, true, 30), (109, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse6_subset r hr


end ProofLab.Erdos1011N41
