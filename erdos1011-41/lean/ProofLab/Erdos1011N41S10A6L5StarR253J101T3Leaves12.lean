import ProofLab.Erdos1011N41S10A6L5StarR253J101T3Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(916, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(916, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse12)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (5, true, 5), (6, true, 5), (8, true, 5), (9, true, 10), (10, true, 10), (11, true, 5), (15, true, 10), (16, true, 2), (19, true, 5), (20, true, 5), (22, true, 2), (24, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (31, true, 6), (32, true, 6), (34, true, 5), (35, true, 5), (37, true, 5), (38, true, 10), (39, true, 72), (43, true, 2), (45, true, 2), (47, true, 2), (50, true, 2), (52, true, 2), (53, true, 12), (55, true, 5), (56, true, 10), (57, true, 2), (59, true, 5), (61, true, 5), (63, true, 10), (66, true, 5), (67, true, 10), (69, true, 5), (71, true, 2), (72, true, 2), (73, true, 2), (75, true, 12), (77, true, 10), (78, true, 10), (79, true, 72), (80, true, 2), (82, true, 2), (84, true, 2), (85, true, 12), (88, true, 2), (90, true, 12), (92, true, 6), (93, true, 6), (95, true, 8), (96, true, 4), (97, true, 22), (99, true, 5), (101, true, 10), (102, true, 5), (103, true, 2), (104, true, 3), (105, true, 80), (106, true, 10), (107, true, 10), (108, true, 10), (109, true, 10), (110, true, 10), (112, false, 72), (113, true, 10), (116, true, 92), (117, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse12)
    (cert := [(0, true, 5), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 5), (9, true, 10), (10, true, 10), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 10), (17, true, 1), (18, true, 5), (21, true, 5), (23, true, 1), (25, true, 1), (26, true, 1), (28, true, 1), (30, true, 1), (32, true, 8), (33, true, 3), (34, true, 5), (36, true, 5), (37, true, 5), (40, true, 10), (41, true, 81), (42, true, 71), (44, true, 1), (46, true, 1), (48, true, 1), (49, true, 1), (51, true, 1), (54, true, 11), (55, true, 5), (58, true, 1), (60, true, 5), (62, true, 10), (64, true, 5), (65, true, 5), (67, true, 10), (68, true, 5), (70, true, 1), (72, true, 1), (74, true, 1), (76, true, 11), (81, true, 1), (82, true, 1), (83, true, 1), (86, true, 11), (87, true, 1), (89, true, 8), (91, true, 3), (92, true, 2), (93, true, 9), (94, true, 11), (98, true, 21), (99, true, 5), (100, true, 5), (101, true, 10), (103, true, 1), (104, true, 4), (105, true, 5), (106, true, 10), (107, true, 81), (108, true, 10), (109, true, 9), (110, true, 10), (112, true, 91), (113, false, 71)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse12_subset r hr


end ProofLab.Erdos1011N41
