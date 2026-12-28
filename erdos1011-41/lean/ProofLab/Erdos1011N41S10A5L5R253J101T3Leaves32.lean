import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse32

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf64 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse32)
    (cert := [(0, true, 8), (1, true, 9), (2, true, 31), (3, true, 28), (5, true, 27), (6, true, 28), (8, true, 9), (9, true, 36), (10, true, 36), (12, true, 36), (14, true, 36), (16, true, 8), (17, true, 18), (18, true, 18), (19, true, 8), (20, true, 8), (21, true, 8), (23, true, 8), (25, true, 8), (27, true, 12), (28, true, 20), (29, true, 12), (31, true, 18), (32, true, 219), (33, true, 28), (34, true, 18), (36, true, 18), (37, true, 13), (41, true, 8), (42, true, 36), (43, true, 36), (44, true, 49), (46, true, 36), (47, true, 8), (49, true, 8), (51, true, 8), (53, true, 8), (55, true, 44), (57, true, 18), (59, true, 8), (60, true, 18), (61, true, 36), (62, true, 18), (64, true, 18), (65, true, 18), (66, true, 36), (67, true, 8), (68, true, 8), (70, true, 8), (71, true, 44), (72, true, 8), (73, true, 8), (75, true, 8), (77, true, 44), (78, true, 8), (80, true, 44), (81, true, 25), (82, true, 19), (84, true, 28), (85, true, 16), (87, true, 18), (88, true, 18), (89, true, 36), (90, true, 8), (91, true, 10), (92, true, 36), (93, true, 9), (94, true, 36), (95, true, 36), (96, true, 36), (97, true, 36), (98, false, 219), (107, true, 28), (109, false, 13), (110, true, 121), (111, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse32_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf65 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse32)
    (cert := [(0, true, 13), (1, true, 7), (3, true, 1), (4, true, 7), (6, true, 1), (7, true, 7), (9, true, 14), (11, true, 14), (12, true, 14), (13, true, 14), (15, true, 14), (16, true, 6), (17, true, 7), (18, true, 7), (19, true, 6), (20, true, 6), (21, true, 2), (22, true, 4), (24, true, 6), (25, true, 2), (26, true, 4), (28, true, 6), (29, true, 14), (30, true, 7), (32, true, 70), (33, true, 14), (35, true, 7), (36, true, 7), (38, true, 14), (39, true, 14), (40, true, 14), (41, true, 6), (45, true, 80), (48, true, 6), (50, true, 6), (52, true, 6), (54, true, 6), (56, true, 20), (58, true, 7), (59, true, 6), (60, true, 7), (61, true, 7), (62, true, 7), (63, true, 7), (64, true, 7), (65, true, 7), (66, true, 14), (67, true, 6), (69, true, 6), (70, true, 6), (71, true, 20), (72, true, 6), (74, true, 6), (76, true, 6), (77, true, 20), (79, true, 6), (80, true, 20), (82, true, 8), (83, true, 12), (86, true, 20), (87, true, 7), (88, true, 14), (89, true, 7), (90, true, 6), (91, true, 1), (92, true, 14), (93, true, 14), (94, true, 14), (95, true, 14), (97, true, 14), (98, false, 70), (107, true, 14), (109, true, 42), (111, false, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse32_subset r hr


end ProofLab.Erdos1011N41
