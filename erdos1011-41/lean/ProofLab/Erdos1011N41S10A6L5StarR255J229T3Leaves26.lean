import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse26

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse26)
    (cert := [(0, true, 110), (1, true, 110), (2, true, 110), (4, true, 110), (5, true, 110), (7, true, 110), (8, true, 110), (9, true, 110), (10, true, 110), (16, true, 20), (17, true, 55), (18, true, 55), (19, true, 55), (20, true, 20), (22, true, 20), (23, true, 20), (25, true, 20), (26, true, 20), (28, true, 50), (29, true, 80), (30, true, 110), (31, true, 55), (32, true, 740), (34, true, 55), (35, true, 55), (37, true, 110), (38, true, 90), (39, true, 20), (41, true, 110), (42, true, 20), (44, true, 20), (47, true, 20), (48, true, 20), (50, true, 130), (52, true, 110), (53, true, 66), (54, true, 66), (55, true, 33), (56, true, 66), (57, true, 66), (58, true, 33), (59, true, 11), (60, true, 121), (61, true, 55), (62, true, 55), (63, true, 55), (65, true, 110), (66, true, 20), (69, true, 20), (71, true, 20), (72, true, 20), (74, true, 130), (77, true, 20), (79, true, 20), (80, true, 20), (82, true, 130), (85, true, 20), (86, true, 20), (89, true, 130), (91, true, 10), (93, true, 10), (95, true, 40), (96, true, 90), (97, true, 130), (99, true, 20), (100, true, 35), (101, true, 110), (103, true, 110), (104, true, 110), (105, true, 110), (106, true, 110), (107, true, 90), (110, true, 110), (111, false, 740), (113, true, 110), (114, true, 90), (115, true, 110), (116, true, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse26_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse26)
    (cert := [(1, true, 60), (3, true, 60), (5, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 60), (10, true, 60), (11, true, 5), (12, true, 55), (13, true, 60), (14, true, 60), (15, true, 5), (17, true, 30), (18, true, 30), (19, true, 30), (20, true, 5), (21, true, 5), (23, true, 5), (24, true, 5), (26, true, 5), (27, true, 45), (28, true, 20), (30, true, 60), (31, true, 30), (33, true, 60), (34, true, 30), (35, true, 30), (36, true, 435), (40, true, 5), (43, true, 5), (45, true, 5), (46, true, 5), (49, true, 5), (51, true, 65), (53, true, 36), (54, true, 36), (55, true, 18), (56, true, 30), (57, true, 30), (58, true, 30), (60, true, 60), (61, true, 36), (62, true, 36), (63, true, 18), (64, true, 6), (65, true, 66), (67, true, 5), (68, true, 5), (70, true, 5), (73, true, 5), (75, true, 65), (76, true, 5), (78, true, 5), (81, true, 5), (83, true, 65), (84, true, 5), (87, true, 5), (88, true, 15), (90, true, 50), (92, true, 5), (94, true, 65), (98, true, 65), (99, true, 5), (100, true, 25), (101, true, 60), (102, true, 60), (103, true, 60), (105, true, 55), (106, true, 60), (107, true, 60), (108, true, 60), (110, true, 60), (111, true, 60), (113, false, 435)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse26_subset r hr


end ProofLab.Erdos1011N41
