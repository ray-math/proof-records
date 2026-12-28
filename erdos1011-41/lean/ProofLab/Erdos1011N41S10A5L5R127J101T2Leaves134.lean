import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse134

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf268 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse134)
    (cert := [(1, true, 110), (2, true, 110), (4, true, 110), (5, true, 110), (7, true, 110), (8, true, 110), (9, true, 110), (10, true, 110), (11, true, 110), (13, true, 30), (14, true, 40), (16, true, 70), (17, true, 110), (19, true, 110), (21, true, 22), (22, true, 88), (23, true, 70), (24, true, 10), (25, true, 50), (27, true, 10), (28, true, 70), (29, true, 30), (30, true, 40), (31, true, 110), (32, true, 770), (34, true, 700), (38, true, 70), (40, true, 110), (41, true, 110), (42, true, 110), (46, true, 70), (47, true, 40), (48, true, 30), (49, true, 70), (52, true, 70), (53, true, 110), (54, true, 110), (56, true, 110), (58, true, 70), (59, true, 30), (60, true, 40), (62, true, 70), (63, true, 70), (65, true, 220), (66, true, 70), (70, true, 132), (71, true, 88), (72, true, 110), (73, true, 22), (74, true, 44), (75, true, 22), (76, true, 132), (77, true, 44), (78, true, 110), (81, true, 70), (83, true, 70), (84, true, 70), (86, true, 70), (88, true, 70), (90, true, 15), (91, true, 40), (93, true, 110), (94, true, 110), (95, true, 110), (96, true, 110), (97, true, 110), (98, true, 110), (99, true, 110), (100, false, 770), (111, false, 700)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse134_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf269 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse134)
    (cert := [(0, true, 2), (1, true, 5), (2, true, 5), (3, true, 5), (5, true, 5), (6, true, 5), (8, true, 3), (9, true, 5), (10, true, 45), (11, true, 5), (12, true, 5), (13, true, 1), (15, true, 1), (16, true, 2), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 2), (24, true, 1), (26, true, 1), (28, true, 2), (29, true, 1), (30, true, 1), (31, true, 5), (32, true, 68), (33, true, 20), (35, true, 85), (36, true, 40), (37, true, 40), (39, true, 2), (40, true, 10), (41, true, 10), (43, true, 10), (44, true, 1), (45, true, 1), (47, true, 2), (50, true, 2), (51, true, 2), (53, true, 10), (55, true, 10), (56, true, 10), (57, true, 2), (60, true, 2), (61, true, 2), (64, true, 2), (65, true, 20), (67, true, 2), (68, true, 5), (69, true, 5), (70, true, 5), (71, true, 5), (72, true, 10), (75, true, 20), (79, true, 10), (80, true, 2), (82, true, 2), (84, true, 2), (85, true, 2), (87, true, 1), (89, true, 1), (91, true, 2), (92, true, 3), (93, true, 5), (94, true, 3), (96, true, 5), (97, true, 5), (98, true, 5), (99, true, 5), (100, false, 68), (101, false, 40), (102, false, 40), (110, true, 20), (111, true, 85)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse134_subset r hr


end ProofLab.Erdos1011N41
