import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse186

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf372 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse186)
    (cert := [(0, true, 18), (2, true, 18), (4, true, 18), (5, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 6), (13, true, 6), (14, true, 18), (15, true, 18), (17, true, 18), (19, true, 6), (20, true, 6), (24, true, 6), (25, true, 6), (28, true, 18), (30, true, 18), (32, true, 6), (33, true, 18), (37, true, 18), (38, true, 18), (40, true, 6), (41, true, 6), (43, true, 6), (46, true, 6), (48, true, 18), (50, true, 18), (51, true, 18), (52, true, 6), (54, true, 6), (56, true, 6), (58, true, 6), (60, true, 2), (61, true, 2), (62, true, 20), (63, true, 10), (64, true, 2), (66, true, 6), (67, true, 2), (68, true, 20), (69, true, 2), (70, true, 10), (71, true, 2), (73, true, 2), (74, true, 20), (75, true, 36), (76, true, 18), (78, true, 6), (79, true, 6), (83, true, 6), (85, true, 6), (87, true, 6), (89, true, 6), (90, true, 3), (91, true, 18), (94, true, 18), (95, true, 18), (97, true, 18), (100, true, 18), (101, true, 18), (102, true, 18), (103, false, 54), (106, true, 18), (107, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse186_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf373 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse186)
    (cert := [(1, true, 18), (3, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 6), (11, true, 9), (12, true, 15), (14, true, 18), (15, true, 12), (16, true, 6), (17, true, 18), (18, true, 12), (19, true, 3), (21, true, 15), (22, true, 12), (23, true, 3), (25, true, 6), (26, true, 9), (27, true, 117), (29, true, 36), (31, true, 15), (34, true, 18), (35, true, 8), (36, true, 10), (38, true, 18), (39, true, 15), (42, true, 15), (44, true, 15), (45, true, 15), (47, true, 2), (48, true, 16), (49, true, 8), (50, true, 10), (51, true, 18), (53, true, 15), (55, true, 15), (57, true, 15), (59, true, 15), (60, true, 20), (61, true, 2), (63, true, 14), (65, true, 15), (68, true, 12), (71, true, 20), (72, true, 4), (73, true, 2), (74, true, 20), (75, true, 36), (76, true, 18), (77, true, 15), (80, true, 9), (81, true, 6), (82, true, 15), (84, true, 15), (86, true, 12), (87, true, 3), (88, true, 6), (89, true, 3), (92, true, 18), (93, true, 18), (95, true, 18), (96, true, 18), (97, true, 18), (100, true, 18), (101, true, 18), (102, true, 18), (103, false, 54), (105, false, 117), (106, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse186_subset r hr


end ProofLab.Erdos1011N41
