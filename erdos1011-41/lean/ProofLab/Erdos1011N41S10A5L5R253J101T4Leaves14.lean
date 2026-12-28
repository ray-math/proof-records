import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse14)
    (cert := [(2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (10, true, 1), (11, true, 1), (12, true, 2), (13, true, 2), (15, true, 2), (16, true, 6), (20, true, 8), (23, true, 2), (24, true, 4), (25, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 4), (40, true, 2), (41, true, 30), (43, true, 8), (44, true, 30), (48, true, 8), (49, true, 8), (55, true, 8), (56, true, 8), (61, true, 6), (62, true, 2), (64, true, 2), (65, true, 10), (66, true, 4), (68, true, 8), (70, true, 16), (75, true, 8), (80, true, 8), (82, true, 6), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 4), (87, true, 8), (89, true, 8), (91, true, 4), (92, true, 2), (93, true, 10), (94, true, 8), (95, true, 10), (96, true, 6), (99, true, 4), (101, true, 2), (102, true, 2), (103, true, 2), (104, true, 2), (107, true, 2), (111, false, 8), (112, false, 30), (113, false, 8), (114, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse14_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse14)
    (cert := [(0, true, 22), (1, true, 22), (6, true, 11), (7, true, 11), (8, true, 22), (9, true, 16), (10, true, 22), (12, true, 22), (13, true, 22), (14, true, 22), (15, true, 11), (16, true, 22), (17, true, 11), (18, true, 11), (19, true, 22), (21, true, 2), (22, true, 22), (24, true, 2), (25, true, 22), (26, true, 44), (27, true, 44), (28, true, 44), (29, true, 22), (30, true, 22), (31, true, 22), (32, true, 22), (33, true, 88), (38, true, 2), (39, true, 22), (40, true, 264), (41, true, 434), (42, true, 2), (43, true, 22), (45, true, 22), (46, true, 22), (47, true, 2), (49, true, 550), (50, true, 44), (51, true, 44), (52, true, 44), (53, true, 44), (54, true, 44), (55, true, 88), (57, true, 2), (58, true, 22), (59, true, 242), (60, true, 44), (63, true, 24), (67, true, 68), (69, true, 24), (71, true, 68), (72, true, 44), (73, true, 44), (74, true, 44), (75, true, 88), (76, true, 44), (77, true, 22), (78, true, 22), (79, true, 44), (80, true, 88), (81, true, 44), (82, true, 88), (86, true, 88), (88, true, 88), (90, true, 24), (91, true, 16), (93, true, 52), (97, true, 4), (98, true, 2), (100, true, 20), (103, true, 22), (105, true, 11), (106, true, 22), (107, true, 264), (111, false, 4), (112, false, 434), (113, false, 550), (114, true, 22), (115, false, 242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse14_subset r hr


end ProofLab.Erdos1011N41
