import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse278

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf556 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse278)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 2), (8, true, 2), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (18, true, 14), (19, true, 90), (20, true, 12), (21, true, 12), (22, true, 12), (23, true, 12), (24, true, 22), (27, true, 2), (28, true, 78), (30, true, 6), (31, true, 6), (33, true, 6), (34, true, 12), (35, true, 102), (36, true, 2), (37, true, 12), (41, true, 2), (42, true, 2), (44, true, 2), (45, true, 14), (46, true, 12), (47, true, 12), (48, true, 6), (49, true, 6), (51, true, 6), (52, true, 2), (54, true, 2), (56, true, 2), (57, true, 2), (60, true, 4), (61, true, 10), (62, true, 12), (63, true, 6), (66, true, 2), (67, true, 6), (69, true, 12), (71, true, 6), (72, true, 6), (73, true, 6), (75, true, 2), (76, true, 2), (78, true, 14), (79, true, 2), (81, true, 2), (82, true, 14), (84, true, 2), (85, true, 14), (86, true, 10), (88, true, 4), (92, true, 1), (93, true, 5), (94, true, 12), (95, true, 12), (96, true, 12), (97, true, 12), (98, true, 12), (100, true, 24), (101, true, 114), (102, true, 22), (104, false, 78), (105, true, 114), (106, false, 12), (107, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse278_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf557 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse278)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 32), (7, true, 2), (9, true, 2), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (18, true, 10), (19, true, 70), (20, true, 8), (21, true, 8), (22, true, 8), (23, true, 8), (25, true, 24), (26, true, 24), (27, true, 2), (28, true, 62), (29, true, 8), (32, true, 8), (33, true, 8), (34, true, 8), (36, true, 2), (38, true, 8), (39, true, 54), (40, true, 62), (41, true, 2), (42, true, 2), (43, true, 2), (45, true, 10), (48, true, 8), (50, true, 8), (51, true, 8), (52, true, 2), (53, true, 2), (55, true, 2), (58, true, 2), (59, true, 6), (61, true, 4), (64, true, 8), (65, true, 8), (66, true, 2), (67, true, 8), (68, true, 8), (70, true, 8), (73, true, 16), (74, true, 8), (75, true, 2), (77, true, 2), (78, true, 10), (79, true, 2), (80, true, 2), (82, true, 10), (83, true, 2), (85, true, 10), (86, true, 6), (87, true, 2), (89, true, 2), (90, true, 1), (91, true, 3), (94, true, 8), (95, true, 8), (96, true, 8), (97, true, 8), (98, true, 8), (100, true, 16), (101, true, 86), (103, false, 24), (104, false, 62), (105, true, 8), (106, true, 124), (107, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse278_subset r hr


end ProofLab.Erdos1011N41
