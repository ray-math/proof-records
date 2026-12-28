import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse229

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf458 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse229)
    (cert := [(0, true, 4), (1, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (11, true, 2), (13, true, 2), (15, true, 2), (16, true, 4), (19, true, 4), (20, true, 4), (22, true, 4), (24, true, 8), (27, true, 4), (28, true, 76), (30, true, 4), (31, true, 4), (32, true, 2), (34, true, 2), (37, true, 1), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 44), (43, true, 4), (44, true, 4), (45, true, 4), (46, true, 80), (47, true, 5), (48, true, 8), (50, true, 2), (51, true, 40), (53, true, 2), (56, true, 4), (58, true, 44), (59, true, 2), (61, true, 4), (62, true, 4), (63, true, 4), (64, true, 4), (66, true, 8), (68, true, 4), (69, true, 2), (70, true, 4), (72, true, 2), (73, true, 4), (75, true, 3), (76, true, 3), (77, true, 4), (78, true, 4), (80, true, 8), (81, true, 4), (82, true, 4), (84, true, 8), (86, true, 4), (87, true, 8), (88, true, 8), (90, true, 2), (91, true, 80), (92, true, 4), (93, true, 4), (94, true, 4), (97, false, 76), (100, true, 141), (101, true, 48), (102, true, 4), (105, true, 4), (106, false, 3), (107, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse229_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf459 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse229)
    (cert := [(1, true, 4), (2, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (10, true, 4), (12, true, 2), (14, true, 2), (15, true, 2), (17, true, 4), (18, true, 4), (21, true, 4), (23, true, 4), (25, true, 8), (26, true, 48), (27, true, 4), (28, true, 76), (29, true, 80), (30, true, 4), (31, true, 4), (33, true, 2), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 4), (45, true, 4), (48, true, 8), (49, true, 2), (52, true, 4), (54, true, 2), (55, true, 4), (56, true, 4), (57, true, 3), (58, true, 46), (59, true, 2), (60, true, 44), (61, true, 4), (62, true, 4), (63, true, 4), (65, true, 4), (66, true, 8), (67, true, 4), (68, true, 2), (70, true, 4), (71, true, 4), (74, true, 2), (75, true, 3), (76, true, 3), (77, true, 4), (79, true, 4), (80, true, 8), (81, true, 4), (83, true, 4), (84, true, 8), (85, true, 4), (87, true, 8), (89, true, 8), (90, true, 2), (91, true, 80), (92, true, 4), (93, true, 4), (94, true, 4), (95, true, 4), (97, false, 76), (98, true, 80), (99, true, 48), (100, true, 12), (101, true, 57), (102, true, 4), (105, true, 4), (106, false, 3), (107, true, 4), (108, false, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse229_subset r hr


end ProofLab.Erdos1011N41
