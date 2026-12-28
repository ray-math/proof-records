import ProofLab.Erdos1011N41S10A6L5StarR253J101T3Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse13)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (6, true, 8), (8, true, 9), (9, true, 9), (10, true, 9), (11, true, 18), (12, true, 18), (13, true, 9), (15, true, 18), (16, true, 18), (17, true, 18), (18, true, 2), (19, true, 9), (22, true, 9), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 8), (29, true, 12), (30, true, 9), (32, true, 9), (34, true, 9), (35, true, 18), (36, true, 16), (37, true, 18), (38, true, 2), (39, true, 148), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (46, true, 20), (47, true, 9), (49, true, 2), (50, true, 9), (52, true, 9), (55, true, 18), (57, true, 9), (59, true, 18), (60, true, 9), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 6), (66, true, 14), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 20), (71, true, 2), (73, true, 20), (74, true, 14), (75, true, 6), (77, true, 20), (79, true, 38), (82, true, 9), (83, true, 18), (84, true, 9), (88, true, 2), (89, true, 7), (90, true, 18), (91, true, 18), (92, true, 18), (93, true, 8), (94, true, 18), (95, true, 18), (96, true, 18), (97, true, 16), (98, true, 18), (99, false, 148)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse13_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse13)
    (cert := [(2, true, 11), (3, true, 14), (4, true, 3), (5, true, 14), (6, true, 14), (7, true, 3), (8, true, 14), (9, true, 11), (11, true, 14), (12, true, 14), (13, true, 3), (14, true, 14), (16, true, 14), (19, true, 11), (20, true, 5), (21, true, 6), (28, true, 14), (31, true, 11), (33, true, 11), (34, true, 11), (35, true, 14), (36, true, 42), (37, true, 14), (40, true, 14), (45, true, 14), (47, true, 11), (48, true, 42), (51, true, 11), (53, true, 3), (54, true, 3), (55, true, 3), (56, true, 16), (57, true, 3), (58, true, 8), (59, true, 9), (60, true, 14), (61, true, 2), (72, true, 14), (74, true, 14), (76, true, 14), (78, true, 28), (80, true, 3), (81, true, 8), (83, true, 6), (84, true, 19), (85, true, 8), (86, true, 8), (87, true, 4), (89, true, 3), (90, true, 14), (91, true, 14), (92, true, 14), (94, true, 14), (95, true, 11), (96, true, 14), (97, true, 42), (98, true, 14), (99, true, 14), (100, false, 14), (101, false, 14), (103, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse13_subset r hr


end ProofLab.Erdos1011N41
