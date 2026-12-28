import ProofLab.Erdos1011N41S10A6L5StarR253J101T3Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse18)
    (cert := [(0, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 2), (13, true, 6), (30, true, 5), (32, true, 5), (38, true, 5), (53, true, 2), (54, true, 3), (56, true, 2), (57, true, 3), (63, true, 2), (64, true, 3), (65, true, 12), (81, true, 1), (82, true, 4), (86, true, 11), (88, true, 2), (89, true, 3), (90, true, 6), (91, true, 1), (92, true, 4), (94, true, 6), (95, true, 6), (96, true, 6), (97, true, 6), (98, true, 6), (99, true, 6), (100, true, 6), (103, true, 6), (105, true, 1), (106, true, 4), (107, true, 11), (108, true, 4), (110, true, 4), (120, true, 2), (121, true, 1), (122, true, 6), (123, true, 6), (125, true, 6), (126, true, 6), (127, true, 6), (133, true, 42), (135, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse18_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse18)
    (cert := [(0, true, 12), (1, true, 34), (2, true, 34), (4, true, 46), (7, true, 34), (9, true, 34), (10, true, 34), (12, true, 12), (14, true, 12), (15, true, 12), (16, true, 2), (17, true, 10), (18, true, 12), (19, true, 12), (20, true, 12), (21, true, 12), (22, true, 12), (23, true, 12), (24, true, 10), (25, true, 2), (26, true, 12), (27, true, 12), (28, true, 12), (29, true, 34), (31, true, 34), (33, true, 12), (34, true, 12), (35, true, 12), (36, true, 8), (37, true, 4), (38, true, 34), (39, true, 12), (40, true, 10), (41, true, 2), (42, true, 12), (43, true, 12), (44, true, 12), (45, true, 12), (46, true, 12), (47, true, 12), (48, true, 4), (49, true, 8), (50, true, 12), (51, true, 12), (52, true, 12), (54, true, 34), (55, true, 496), (57, true, 46), (58, true, 12), (59, true, 46), (60, true, 12), (61, true, 12), (62, true, 12), (63, true, 12), (64, true, 10), (66, true, 12), (67, true, 44), (68, true, 12), (69, true, 12), (70, true, 12), (71, true, 122), (72, true, 12), (73, true, 12), (74, true, 12), (75, true, 12), (76, true, 12), (77, true, 12), (78, true, 12), (79, true, 12), (80, true, 12), (83, true, 34), (84, true, 22), (85, true, 34), (87, true, 12), (89, true, 34), (93, true, 80), (94, true, 46), (95, true, 46), (96, true, 46), (97, true, 46), (98, true, 46), (99, true, 168), (101, true, 12), (102, true, 12), (103, true, 34), (104, true, 12), (106, true, 34), (107, true, 68), (108, true, 34), (109, true, 12), (111, true, 46), (112, true, 12), (113, true, 12), (114, true, 12), (115, true, 12), (116, true, 12), (117, true, 12), (118, true, 12), (119, true, 12), (120, true, 17), (122, true, 46), (123, true, 46), (124, true, 46), (125, true, 46), (126, true, 46), (127, true, 34), (128, true, 12), (132, true, 46), (133, true, 398), (134, false, 122), (135, true, 56), (136, false, 496)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse18_subset r hr


end ProofLab.Erdos1011N41
