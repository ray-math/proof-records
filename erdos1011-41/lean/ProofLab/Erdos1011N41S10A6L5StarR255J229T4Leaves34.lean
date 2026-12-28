import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse34

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf68 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse34)
    (cert := [(0, true, 6), (1, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 4), (15, true, 1), (16, true, 1), (17, true, 1), (24, true, 2), (27, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (33, true, 4), (37, true, 6), (42, true, 2), (44, true, 6), (45, true, 6), (46, true, 1), (48, true, 2), (49, true, 6), (50, true, 6), (51, true, 1), (53, true, 2), (55, true, 1), (56, true, 1), (57, true, 1), (59, true, 2), (61, true, 1), (62, true, 1), (63, true, 6), (64, true, 6), (71, true, 2), (75, true, 2), (79, true, 2), (82, true, 2), (84, true, 2), (87, true, 1), (88, true, 6), (89, true, 4), (90, true, 6), (91, true, 4), (92, true, 6), (93, true, 4), (94, true, 6), (95, true, 6), (96, true, 6), (97, true, 2), (99, true, 1), (105, true, 4), (107, true, 6), (108, true, 12), (109, true, 12), (110, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse34_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse34)
    (cert := [(2, true, 110), (3, true, 110), (4, true, 110), (5, true, 110), (7, true, 110), (8, true, 110), (9, true, 110), (10, true, 110), (12, true, 110), (13, true, 110), (14, true, 10), (15, true, 55), (16, true, 55), (17, true, 55), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 50), (25, true, 70), (26, true, 100), (27, true, 55), (28, true, 110), (29, true, 55), (30, true, 55), (32, true, 110), (34, true, 110), (35, true, 10), (36, true, 810), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (43, true, 120), (46, true, 66), (47, true, 66), (48, true, 33), (51, true, 55), (52, true, 55), (53, true, 55), (54, true, 110), (57, true, 66), (58, true, 66), (59, true, 33), (60, true, 11), (61, true, 121), (65, true, 10), (66, true, 10), (67, true, 10), (68, true, 10), (69, true, 20), (70, true, 100), (72, true, 10), (73, true, 10), (74, true, 10), (76, true, 120), (77, true, 10), (78, true, 10), (80, true, 120), (81, true, 10), (83, true, 120), (85, true, 120), (86, true, 10), (87, true, 45), (88, true, 110), (92, true, 110), (93, true, 110), (94, true, 100), (95, true, 110), (96, true, 110), (97, true, 110), (101, true, 100), (102, true, 110), (104, true, 110), (106, true, 110), (107, false, 810)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse34_subset r hr


end ProofLab.Erdos1011N41
