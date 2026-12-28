import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse24

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse24)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 5), (4, true, 5), (7, true, 5), (8, true, 10), (9, true, 5), (10, true, 5), (11, true, 10), (12, true, 5), (13, true, 5), (15, true, 5), (16, true, 5), (17, true, 2), (18, true, 5), (20, true, 5), (22, true, 2), (24, true, 2), (26, true, 2), (29, true, 2), (30, true, 2), (31, true, 4), (32, true, 8), (35, true, 5), (36, true, 8), (37, true, 50), (39, true, 5), (40, true, 5), (42, true, 10), (44, true, 10), (45, true, 2), (49, true, 10), (50, true, 10), (51, true, 8), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 12), (57, true, 5), (58, true, 2), (59, true, 5), (61, true, 10), (62, true, 5), (63, true, 5), (66, true, 5), (67, true, 10), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 12), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 12), (76, true, 2), (78, true, 12), (80, true, 6), (81, true, 6), (83, true, 12), (84, true, 5), (85, true, 10), (86, true, 5), (87, true, 2), (88, true, 3), (89, true, 5), (90, true, 10), (91, true, 10), (92, true, 3), (93, true, 5), (94, true, 10), (95, false, 8), (104, false, 50), (106, true, 20), (109, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse24_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse24)
    (cert := [(2, true, 11), (3, true, 22), (5, true, 11), (6, true, 22), (8, true, 22), (10, true, 22), (12, true, 22), (14, true, 22), (17, true, 8), (19, true, 11), (21, true, 11), (23, true, 8), (25, true, 8), (27, true, 4), (28, true, 4), (29, true, 8), (30, true, 8), (31, true, 22), (32, true, 6), (33, true, 2), (34, true, 11), (36, true, 32), (37, true, 146), (38, true, 11), (41, true, 11), (42, true, 22), (43, true, 11), (45, true, 8), (46, true, 22), (47, true, 22), (48, true, 22), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 30), (57, true, 11), (58, true, 8), (59, true, 11), (60, true, 22), (61, true, 11), (64, true, 11), (65, true, 22), (66, true, 11), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 30), (72, true, 8), (73, true, 8), (74, true, 8), (75, true, 30), (77, true, 8), (78, true, 30), (79, true, 22), (81, true, 2), (82, true, 6), (83, true, 30), (84, true, 11), (85, true, 22), (86, true, 11), (87, true, 8), (88, true, 3), (89, true, 22), (90, true, 11), (91, true, 22), (92, true, 14), (93, true, 22), (94, true, 22), (95, false, 32), (104, false, 146), (106, true, 33), (107, true, 66)])
    (bcert := [(67, true, 11)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse24_subset r hr


end ProofLab.Erdos1011N41
