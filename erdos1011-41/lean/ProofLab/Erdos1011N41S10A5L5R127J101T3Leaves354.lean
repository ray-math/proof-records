import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse354

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf708 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse354)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 8), (9, true, 2), (10, true, 2), (16, true, 2), (22, true, 2), (23, true, 2), (26, true, 2), (27, true, 2), (31, true, 2), (34, true, 2), (36, true, 2), (38, true, 2), (40, true, 14), (47, true, 2), (49, true, 2), (51, true, 2), (52, true, 2), (56, true, 2), (59, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (66, true, 8), (68, true, 2), (72, true, 2), (76, true, 2), (79, true, 2), (80, true, 2), (86, true, 2), (87, true, 2), (89, true, 2), (90, true, 4), (92, true, 2), (93, true, 2), (97, true, 2), (98, true, 2), (100, true, 2), (101, true, 2), (104, true, 2), (105, true, 2), (107, true, 2), (109, true, 1), (112, true, 2), (113, true, 2), (114, true, 2), (115, true, 2), (116, true, 2), (123, true, 6), (126, true, 2), (127, false, 20), (128, false, 10), (129, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse354_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf709 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse354)
    (cert := [(0, true, 64), (1, true, 76), (3, true, 76), (4, true, 76), (5, true, 76), (6, true, 76), (7, true, 76), (9, true, 76), (10, true, 76), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 12), (15, true, 12), (16, true, 88), (17, true, 12), (18, true, 12), (19, true, 12), (20, true, 12), (21, true, 64), (22, true, 24), (24, true, 38), (25, true, 12), (26, true, 38), (28, true, 38), (29, true, 12), (30, true, 12), (31, true, 88), (32, true, 12), (33, true, 12), (34, true, 88), (35, true, 12), (36, true, 52), (37, true, 36), (38, true, 88), (39, true, 724), (41, true, 76), (42, true, 12), (43, true, 12), (44, true, 12), (45, true, 12), (46, true, 88), (48, true, 38), (50, true, 12), (51, true, 38), (53, true, 38), (54, true, 12), (55, true, 12), (56, true, 88), (57, true, 12), (58, true, 12), (59, true, 88), (60, true, 12), (61, true, 88), (63, true, 88), (64, true, 38), (65, true, 12), (66, true, 57), (67, true, 38), (69, true, 12), (70, true, 12), (71, true, 88), (73, true, 12), (74, true, 12), (75, true, 88), (77, true, 12), (78, true, 88), (81, true, 16), (82, true, 32), (83, true, 40), (84, true, 12), (85, true, 76), (86, true, 38), (88, true, 12), (89, true, 88), (90, true, 95), (91, true, 19), (94, true, 38), (95, true, 38), (96, true, 38), (99, true, 12), (100, true, 88), (101, true, 88), (102, true, 12), (103, true, 88), (105, true, 88), (106, true, 64), (107, true, 20), (108, true, 4), (110, true, 12), (111, true, 26), (112, true, 76), (113, true, 76), (114, true, 76), (115, true, 76), (116, true, 76), (117, true, 76), (119, true, 76), (122, true, 38), (123, true, 133), (125, true, 38), (126, true, 76), (127, false, 1000), (128, false, 95), (129, true, 76), (130, false, 724)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse354_subset r hr


end ProofLab.Erdos1011N41
