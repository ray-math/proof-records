import ProofLab.Erdos1011N41S10A5L5R253J101T5Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t5_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t5_sparse13)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 7), (3, true, 42), (5, true, 42), (7, true, 24), (9, true, 24), (10, true, 18), (11, true, 42), (12, true, 42), (13, true, 18), (15, true, 42), (17, true, 18), (18, true, 6), (19, true, 24), (27, true, 35), (28, true, 24), (29, true, 42), (30, true, 42), (31, true, 24), (33, true, 18), (34, true, 6), (35, true, 42), (45, true, 35), (46, true, 24), (48, true, 6), (49, true, 18), (51, true, 36), (52, true, 30), (54, true, 24), (56, true, 12), (57, true, 42), (58, true, 12), (62, true, 28), (64, true, 7), (68, true, 14), (69, true, 14), (71, true, 7), (73, true, 35), (76, true, 35), (79, true, 28), (81, true, 7), (82, true, 24), (83, true, 6), (84, true, 42), (85, true, 18), (86, true, 6), (87, true, 6), (88, true, 3), (90, true, 16), (91, true, 2), (92, true, 35), (93, true, 42), (94, true, 42), (97, true, 42), (99, true, 42), (100, true, 42), (101, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse13_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t5_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t5_sparse13)
    (cert := [(0, true, 50), (1, true, 50), (3, true, 25), (4, true, 25), (6, true, 25), (7, true, 50), (8, true, 25), (9, true, 25), (11, true, 50), (12, true, 25), (13, true, 25), (14, true, 25), (15, true, 25), (16, true, 2), (18, true, 25), (20, true, 25), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 40), (27, true, 12), (28, true, 25), (32, true, 25), (34, true, 25), (36, true, 50), (37, true, 50), (38, true, 50), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 46), (45, true, 6), (46, true, 25), (47, true, 2), (49, true, 25), (50, true, 25), (51, true, 25), (52, true, 25), (53, true, 25), (55, true, 50), (58, true, 25), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 4), (63, true, 48), (65, true, 2), (66, true, 2), (67, true, 2), (69, true, 46), (70, true, 6), (72, true, 2), (74, true, 10), (75, true, 42), (77, true, 46), (78, true, 6), (80, true, 46), (81, true, 6), (82, true, 25), (84, true, 50), (85, true, 25), (89, true, 2), (90, true, 23), (92, true, 25), (93, true, 50), (94, true, 50), (95, true, 23), (96, true, 25), (97, true, 50), (98, true, 150)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse13_subset r hr


end ProofLab.Erdos1011N41
