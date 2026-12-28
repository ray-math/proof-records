import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse23

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse23)
    (cert := [(0, true, 110), (1, true, 110), (3, true, 110), (4, true, 110), (5, true, 110), (6, true, 110), (7, true, 110), (8, true, 110), (9, true, 110), (13, true, 20), (15, true, 55), (16, true, 55), (17, true, 55), (18, true, 20), (19, true, 20), (21, true, 20), (23, true, 20), (24, true, 20), (26, true, 30), (27, true, 90), (28, true, 10), (29, true, 90), (30, true, 55), (31, true, 740), (32, true, 55), (33, true, 55), (34, true, 110), (37, true, 110), (38, true, 20), (40, true, 110), (41, true, 20), (42, true, 20), (44, true, 20), (46, true, 20), (48, true, 130), (50, true, 110), (51, true, 66), (52, true, 66), (53, true, 33), (54, true, 66), (55, true, 66), (56, true, 33), (57, true, 11), (58, true, 121), (59, true, 55), (60, true, 55), (61, true, 55), (63, true, 110), (64, true, 20), (65, true, 20), (67, true, 20), (69, true, 20), (71, true, 130), (73, true, 20), (75, true, 20), (76, true, 20), (77, true, 130), (78, true, 20), (80, true, 20), (82, true, 130), (84, true, 20), (86, true, 40), (88, true, 90), (89, true, 130), (91, true, 20), (92, true, 35), (93, true, 90), (94, true, 110), (95, true, 110), (97, true, 110), (98, true, 110), (99, true, 110), (101, true, 90), (102, false, 740), (105, true, 110), (106, true, 110), (107, true, 110), (108, true, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse23_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse23)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (12, true, 70), (14, true, 10), (15, true, 35), (16, true, 35), (17, true, 35), (18, true, 10), (19, true, 10), (20, true, 10), (22, true, 10), (24, true, 10), (25, true, 40), (26, true, 40), (29, true, 70), (30, true, 35), (31, true, 50), (32, true, 35), (33, true, 35), (35, true, 70), (36, true, 570), (39, true, 10), (41, true, 10), (43, true, 10), (45, true, 10), (47, true, 10), (49, true, 80), (51, true, 42), (52, true, 42), (53, true, 21), (54, true, 35), (55, true, 35), (56, true, 35), (58, true, 70), (59, true, 42), (60, true, 42), (61, true, 21), (62, true, 7), (63, true, 77), (64, true, 10), (66, true, 10), (68, true, 10), (70, true, 10), (72, true, 80), (73, true, 10), (74, true, 10), (76, true, 10), (77, true, 80), (79, true, 10), (81, true, 10), (83, true, 80), (85, true, 10), (87, true, 80), (90, true, 80), (91, true, 10), (92, true, 25), (93, true, 70), (95, true, 60), (96, true, 70), (97, true, 70), (98, true, 70), (99, true, 70), (101, true, 70), (102, false, 50), (104, true, 70), (106, false, 570)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse23_subset r hr


end ProofLab.Erdos1011N41
