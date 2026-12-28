import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse297

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf594 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse297)
    (cert := [(0, true, 22), (2, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (11, true, 22), (12, true, 22), (13, true, 12), (16, true, 12), (17, true, 11), (18, true, 11), (19, true, 11), (23, true, 12), (24, true, 10), (25, true, 2), (27, true, 12), (28, true, 12), (30, true, 22), (31, true, 22), (32, true, 22), (34, true, 12), (35, true, 11), (37, true, 11), (38, true, 11), (39, true, 8), (40, true, 4), (43, true, 12), (45, true, 2), (47, true, 10), (49, true, 2), (50, true, 10), (51, true, 11), (53, true, 11), (54, true, 11), (55, true, 12), (58, true, 12), (59, true, 12), (61, true, 12), (64, true, 11), (65, true, 22), (68, true, 12), (71, true, 22), (72, true, 11), (75, true, 11), (76, true, 22), (80, true, 12), (83, true, 12), (84, true, 12), (86, true, 4), (87, true, 8), (88, true, 12), (92, true, 1), (93, true, 10), (94, true, 22), (95, true, 22), (97, true, 22), (99, true, 22), (100, true, 22), (103, true, 22), (105, true, 22), (107, true, 22), (108, true, 22), (110, false, 98), (112, true, 22), (113, true, 22), (115, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse297_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf595 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse297)
    (cert := [(0, true, 168), (1, true, 168), (3, true, 168), (4, true, 168), (5, true, 168), (7, true, 168), (8, true, 168), (9, true, 21), (10, true, 168), (11, true, 168), (12, true, 168), (14, true, 47), (15, true, 47), (17, true, 147), (18, true, 147), (19, true, 21), (20, true, 126), (21, true, 41), (22, true, 6), (24, true, 47), (26, true, 47), (29, true, 47), (33, true, 47), (36, true, 147), (37, true, 147), (38, true, 147), (41, true, 47), (42, true, 20), (44, true, 27), (46, true, 20), (48, true, 27), (50, true, 47), (51, true, 147), (52, true, 147), (54, true, 147), (56, true, 47), (57, true, 47), (60, true, 47), (62, true, 47), (63, true, 21), (64, true, 21), (65, true, 21), (66, true, 168), (67, true, 84), (68, true, 13), (69, true, 34), (70, true, 315), (73, true, 126), (74, true, 42), (75, true, 21), (76, true, 168), (77, true, 84), (78, true, 126), (79, true, 20), (81, true, 27), (82, true, 47), (85, true, 47), (87, true, 47), (89, true, 47), (90, true, 26), (91, true, 37), (93, true, 21), (94, true, 168), (96, true, 168), (97, true, 168), (98, true, 168), (99, true, 168), (100, true, 42), (103, true, 168), (110, true, 168), (111, false, 903)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse297_subset r hr


end ProofLab.Erdos1011N41
