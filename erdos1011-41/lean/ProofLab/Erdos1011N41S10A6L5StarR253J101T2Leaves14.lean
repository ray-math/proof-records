import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse14)
    (cert := [(0, true, 10), (1, true, 8), (3, true, 2), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 2), (17, true, 5), (19, true, 5), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 4), (26, true, 8), (29, true, 5), (31, true, 5), (34, true, 5), (35, true, 10), (37, true, 16), (38, true, 2), (39, true, 86), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (46, true, 12), (47, true, 5), (48, true, 10), (49, true, 2), (51, true, 5), (55, true, 10), (56, true, 5), (59, true, 5), (60, true, 5), (61, true, 10), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 8), (66, true, 4), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 6), (72, true, 6), (73, true, 2), (75, true, 12), (76, true, 4), (77, true, 8), (80, true, 12), (82, true, 22), (83, true, 5), (85, true, 5), (87, true, 10), (96, true, 2), (97, true, 3), (98, true, 10), (99, true, 10), (100, true, 10), (101, true, 10), (102, true, 10), (103, true, 8), (107, false, 16), (109, false, 86), (110, true, 10), (111, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse14_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse14)
    (cert := [(2, true, 18), (3, true, 18), (5, true, 36), (7, true, 18), (8, true, 18), (9, true, 36), (10, true, 18), (13, true, 18), (16, true, 10), (18, true, 44), (19, true, 54), (25, true, 18), (26, true, 18), (27, true, 18), (28, true, 44), (29, true, 10), (30, true, 54), (32, true, 180), (33, true, 180), (36, true, 18), (37, true, 342), (40, true, 18), (45, true, 54), (47, true, 54), (50, true, 44), (51, true, 10), (52, true, 22), (53, true, 44), (54, true, 42), (57, true, 18), (58, true, 36), (60, true, 108), (66, true, 54), (70, true, 18), (71, true, 36), (74, true, 54), (76, true, 18), (77, true, 18), (78, true, 18), (79, true, 54), (81, true, 108), (83, true, 10), (84, true, 44), (86, true, 74), (88, true, 34), (89, true, 26), (90, true, 12), (91, true, 44), (92, true, 24), (93, true, 36), (94, true, 18), (95, true, 27), (98, true, 18), (99, true, 18), (100, true, 18), (101, true, 18), (102, true, 18), (104, false, 18), (105, true, 180), (107, false, 342), (109, true, 18), (110, false, 234)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse14_subset r hr


end ProofLab.Erdos1011N41
