import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse24

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse24)
    (cert := [(0, true, 10), (1, true, 5), (2, true, 10), (3, true, 10), (5, true, 5), (6, true, 9), (7, true, 10), (8, true, 6), (9, true, 10), (10, true, 10), (12, true, 4), (13, true, 6), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 6), (19, true, 6), (20, true, 2), (21, true, 4), (22, true, 6), (24, true, 6), (25, true, 16), (28, true, 1), (29, true, 50), (30, true, 5), (31, true, 131), (32, true, 5), (33, true, 5), (34, true, 10), (35, true, 5), (36, true, 5), (37, true, 4), (38, true, 6), (39, true, 10), (40, true, 11), (41, true, 1), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 16), (48, true, 1), (49, true, 1), (50, true, 40), (54, true, 15), (55, true, 5), (57, true, 10), (60, true, 5), (61, true, 5), (64, true, 15), (66, true, 5), (67, true, 5), (68, true, 6), (69, true, 6), (70, true, 2), (71, true, 4), (72, true, 6), (73, true, 16), (74, true, 1), (75, true, 1), (76, true, 6), (77, true, 6), (79, true, 6), (80, true, 16), (81, true, 1), (82, true, 1), (83, true, 6), (85, true, 6), (86, true, 16), (87, true, 1), (88, true, 1), (89, true, 4), (90, true, 2), (91, true, 6), (93, true, 10), (94, true, 1), (95, true, 16), (96, true, 1), (97, true, 1), (98, true, 1), (99, true, 4), (101, true, 10), (102, true, 10), (103, true, 1), (104, true, 10), (105, true, 10), (106, true, 10), (107, true, 4), (108, true, 10), (109, false, 1), (110, true, 50), (111, false, 131), (112, true, 20), (113, true, 20), (114, false, 1), (115, true, 11), (116, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse24_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse24)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 3), (12, true, 6), (13, true, 1), (14, true, 5), (15, true, 5), (16, true, 5), (18, true, 1), (19, true, 1), (21, true, 1), (23, true, 1), (24, true, 1), (26, true, 7), (27, true, 4), (29, true, 10), (30, true, 5), (31, true, 55), (32, true, 5), (33, true, 5), (39, true, 10), (40, true, 10), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 11), (51, true, 10), (52, true, 6), (53, true, 6), (54, true, 3), (55, true, 6), (56, true, 6), (57, true, 3), (58, true, 1), (59, true, 11), (62, true, 5), (63, true, 5), (64, true, 5), (65, true, 10), (68, true, 1), (69, true, 1), (71, true, 1), (72, true, 1), (73, true, 11), (76, true, 1), (78, true, 1), (79, true, 1), (80, true, 11), (84, true, 1), (85, true, 1), (86, true, 11), (89, true, 1), (92, true, 1), (93, true, 10), (95, true, 11), (99, true, 1), (100, true, 4), (101, true, 10), (102, true, 10), (104, true, 10), (105, true, 10), (106, true, 10), (107, true, 9), (110, true, 10), (111, false, 55), (113, true, 10), (115, true, 10), (116, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse24_subset r hr


end ProofLab.Erdos1011N41
