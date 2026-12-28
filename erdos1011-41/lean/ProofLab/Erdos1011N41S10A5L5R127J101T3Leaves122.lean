import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse122

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf244 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse122)
    (cert := [(0, true, 22), (1, true, 22), (4, true, 22), (7, true, 22), (9, true, 22), (10, true, 22), (11, true, 22), (12, true, 18), (14, true, 18), (15, true, 22), (18, true, 22), (20, true, 22), (22, true, 18), (23, true, 18), (24, true, 18), (25, true, 18), (26, true, 22), (28, true, 18), (30, true, 22), (32, true, 22), (33, true, 22), (34, true, 88), (35, true, 8), (36, true, 4), (37, true, 6), (38, true, 14), (41, true, 4), (43, true, 18), (45, true, 14), (46, true, 4), (48, true, 22), (51, true, 22), (52, true, 66), (55, true, 4), (56, true, 8), (57, true, 4), (58, true, 2), (59, true, 18), (60, true, 18), (61, true, 18), (63, true, 44), (64, true, 4), (65, true, 14), (67, true, 22), (69, true, 22), (72, true, 22), (73, true, 44), (76, true, 22), (77, true, 18), (79, true, 18), (80, true, 18), (81, true, 18), (82, true, 18), (83, true, 7), (84, true, 4), (86, true, 22), (87, true, 22), (88, true, 22), (89, true, 22), (90, true, 22), (91, false, 180), (92, true, 22), (93, true, 22), (94, true, 22), (95, true, 22), (97, true, 88), (98, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse122_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf245 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse122)
    (cert := [(0, true, 90), (2, true, 20), (3, true, 20), (4, true, 90), (5, true, 90), (6, true, 90), (7, true, 50), (8, true, 40), (9, true, 90), (10, true, 90), (11, true, 90), (13, true, 50), (14, true, 50), (15, true, 70), (16, true, 20), (17, true, 72), (19, true, 18), (21, true, 90), (22, true, 50), (23, true, 50), (24, true, 50), (25, true, 50), (26, true, 90), (27, true, 670), (28, true, 50), (29, true, 90), (31, true, 36), (32, true, 54), (33, true, 90), (35, true, 50), (39, true, 40), (40, true, 10), (42, true, 20), (43, true, 30), (44, true, 50), (47, true, 90), (49, true, 36), (50, true, 54), (53, true, 90), (54, true, 10), (55, true, 40), (59, true, 50), (60, true, 50), (61, true, 50), (62, true, 180), (64, true, 50), (66, true, 18), (68, true, 72), (70, true, 108), (71, true, 18), (72, true, 90), (73, true, 90), (74, true, 90), (75, true, 90), (77, true, 10), (78, true, 40), (79, true, 50), (80, true, 50), (81, true, 50), (82, true, 50), (83, true, 5), (84, true, 40), (85, true, 90), (86, true, 90), (87, true, 90), (88, true, 90), (89, true, 90), (90, true, 90), (91, false, 460), (92, true, 90), (93, true, 90), (94, true, 90), (95, true, 90), (100, false, 670)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse122_subset r hr


end ProofLab.Erdos1011N41
