import ProofLab.Erdos1011N41S10A6L5StarR253J229T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J229t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 3 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 3 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J229t3_sparse1)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 5), (10, true, 25), (11, true, 30), (12, true, 30), (16, true, 5), (17, true, 30), (19, true, 30), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 10), (28, true, 25), (30, true, 6), (31, true, 6), (32, true, 18), (34, true, 30), (35, true, 30), (36, true, 255), (40, true, 5), (42, true, 5), (44, true, 5), (46, true, 5), (48, true, 5), (49, true, 5), (52, true, 35), (54, true, 30), (55, true, 6), (56, true, 6), (58, true, 36), (59, true, 18), (60, true, 6), (61, true, 30), (64, true, 30), (66, true, 30), (68, true, 5), (70, true, 5), (72, true, 5), (74, true, 5), (76, true, 5), (78, true, 35), (79, true, 5), (81, true, 5), (82, true, 5), (83, true, 5), (86, true, 35), (88, true, 5), (89, true, 5), (91, true, 5), (92, true, 25), (93, true, 10), (94, true, 5), (97, true, 35), (99, true, 10), (100, true, 25), (103, true, 35), (105, true, 5), (106, true, 10), (108, true, 30), (109, true, 30), (110, true, 30), (111, true, 30), (112, true, 30), (113, true, 30), (114, true, 25), (115, true, 30), (116, true, 30), (118, false, 255)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J229t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J229t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 3 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 3 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J229t3_sparse1)
    (cert := [(0, true, 20), (2, true, 20), (3, true, 16), (4, true, 12), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (10, true, 2), (13, true, 18), (14, true, 18), (15, true, 2), (17, true, 20), (18, true, 4), (19, true, 12), (20, true, 4), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 12), (29, true, 10), (31, true, 20), (33, true, 20), (35, true, 20), (37, true, 130), (38, true, 110), (39, true, 2), (41, true, 2), (43, true, 2), (45, true, 2), (47, true, 2), (50, true, 2), (51, true, 22), (53, true, 20), (56, true, 12), (57, true, 4), (59, true, 20), (60, true, 4), (62, true, 20), (63, true, 4), (65, true, 20), (66, true, 24), (67, true, 2), (69, true, 2), (71, true, 2), (73, true, 2), (75, true, 2), (77, true, 22), (79, true, 2), (80, true, 2), (82, true, 2), (84, true, 2), (85, true, 22), (87, true, 2), (89, true, 2), (90, true, 2), (92, true, 22), (95, true, 2), (96, true, 22), (98, true, 16), (100, true, 6), (101, true, 14), (102, true, 8), (104, true, 1), (106, true, 9), (107, true, 130), (108, true, 20), (109, true, 20), (110, true, 20), (111, true, 2), (112, true, 8), (113, true, 20), (114, true, 20), (115, true, 20), (116, true, 20), (118, true, 130), (119, false, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J229t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
