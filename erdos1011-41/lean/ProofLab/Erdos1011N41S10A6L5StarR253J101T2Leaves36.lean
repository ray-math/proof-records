import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse36

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf72 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse36)
    (cert := [(2, true, 14), (3, true, 14), (6, true, 14), (8, true, 106), (9, true, 14), (11, true, 14), (13, true, 14), (15, true, 12), (17, true, 2), (19, true, 2), (22, true, 7), (24, true, 7), (25, true, 2), (26, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 4), (33, true, 12), (34, true, 7), (35, true, 7), (37, true, 106), (38, true, 92), (42, true, 14), (43, true, 14), (45, true, 2), (46, true, 14), (47, true, 12), (49, true, 2), (51, true, 2), (53, true, 2), (54, true, 2), (56, true, 16), (58, true, 7), (59, true, 7), (61, true, 2), (62, true, 7), (63, true, 7), (65, true, 14), (66, true, 7), (68, true, 14), (69, true, 7), (71, true, 2), (74, true, 2), (75, true, 2), (77, true, 16), (79, true, 2), (81, true, 2), (82, true, 2), (84, true, 16), (86, true, 2), (87, true, 2), (90, true, 12), (91, true, 2), (93, true, 8), (94, true, 8), (95, true, 16), (97, true, 30), (99, true, 7), (101, true, 7), (102, true, 14), (103, true, 2), (104, true, 5), (105, true, 12), (106, true, 14), (107, true, 14), (108, true, 14), (109, true, 14), (110, true, 14), (111, false, 92), (113, true, 14), (114, true, 26), (115, true, 7), (116, true, 99), (117, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse36_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf73 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse36)
    (cert := [(0, true, 10), (1, true, 5), (2, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 10), (9, true, 5), (10, true, 10), (11, true, 10), (12, true, 5), (14, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (20, true, 2), (21, true, 5), (23, true, 5), (25, true, 2), (27, true, 2), (28, true, 2), (30, true, 2), (31, true, 2), (32, true, 6), (33, true, 6), (34, true, 5), (35, true, 5), (36, true, 5), (39, true, 10), (40, true, 10), (41, true, 32), (44, true, 2), (48, true, 80), (50, true, 2), (51, true, 2), (52, true, 2), (55, true, 2), (57, true, 12), (58, true, 5), (60, true, 2), (62, true, 5), (64, true, 5), (65, true, 10), (67, true, 5), (69, true, 10), (70, true, 5), (72, true, 2), (73, true, 2), (76, true, 2), (78, true, 12), (80, true, 2), (81, true, 2), (83, true, 2), (85, true, 12), (86, true, 2), (88, true, 4), (89, true, 8), (92, true, 6), (93, true, 6), (96, true, 12), (98, true, 22), (99, true, 5), (100, true, 5), (101, true, 10), (103, true, 2), (104, true, 3), (105, true, 10), (106, true, 10), (107, true, 8), (108, true, 10), (109, true, 10), (111, true, 20), (112, false, 32), (116, false, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse36_subset r hr


end ProofLab.Erdos1011N41
