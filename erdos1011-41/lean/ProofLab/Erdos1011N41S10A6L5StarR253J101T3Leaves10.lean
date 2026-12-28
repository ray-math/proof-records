import ProofLab.Erdos1011N41S10A6L5StarR253J101T3Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse10)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (9, true, 10), (11, true, 10), (13, true, 10), (15, true, 2), (16, true, 5), (18, true, 5), (20, true, 2), (22, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 6), (30, true, 6), (32, true, 5), (33, true, 5), (35, true, 5), (36, true, 10), (37, true, 72), (38, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (45, true, 2), (46, true, 12), (48, true, 5), (52, true, 2), (54, true, 5), (57, true, 5), (58, true, 10), (60, true, 5), (61, true, 10), (62, true, 5), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 12), (68, true, 10), (69, true, 10), (70, true, 82), (71, true, 2), (72, true, 2), (74, true, 2), (76, true, 12), (78, true, 2), (79, true, 12), (80, true, 6), (81, true, 6), (83, true, 6), (85, true, 6), (86, true, 22), (87, true, 5), (89, true, 5), (91, true, 10), (95, true, 2), (96, true, 3), (97, true, 82), (98, true, 10), (99, true, 8), (100, true, 10), (101, true, 10), (104, false, 72), (107, true, 102), (108, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse10_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse10)
    (cert := [(0, true, 100), (2, true, 289), (4, true, 129), (5, true, 289), (6, true, 129), (7, true, 129), (8, true, 129), (9, true, 129), (10, true, 31), (12, true, 27), (13, true, 129), (14, true, 29), (16, true, 78), (17, true, 49), (18, true, 2), (19, true, 125), (21, true, 29), (23, true, 29), (24, true, 29), (26, true, 29), (27, true, 29), (28, true, 100), (29, true, 71), (30, true, 14), (31, true, 86), (32, true, 41), (34, true, 127), (35, true, 127), (37, true, 1415), (38, true, 29), (39, true, 129), (40, true, 29), (41, true, 29), (43, true, 29), (44, true, 29), (46, true, 185), (47, true, 127), (49, true, 129), (50, true, 1544), (51, true, 289), (52, true, 29), (53, true, 119), (55, true, 8), (56, true, 121), (57, true, 162), (59, true, 127), (61, true, 2), (63, true, 281), (64, true, 29), (65, true, 29), (66, true, 29), (67, true, 185), (71, true, 29), (73, true, 29), (75, true, 29), (76, true, 185), (77, true, 28), (78, true, 1), (79, true, 185), (80, true, 100), (81, true, 71), (82, true, 14), (84, true, 71), (85, true, 114), (86, true, 341), (87, true, 127), (88, true, 162), (90, true, 121), (92, true, 160), (93, true, 98), (94, true, 49), (95, true, 29), (97, true, 1544), (98, true, 129), (99, true, 129), (100, true, 129), (101, true, 129), (102, true, 129), (104, false, 1415), (105, true, 1962), (106, true, 129), (107, false, 258)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse10_subset r hr


end ProofLab.Erdos1011N41
