import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse261

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf522 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse261)
    (cert := [(0, true, 90), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (7, true, 12), (8, true, 12), (10, true, 2), (12, true, 2), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 2), (18, true, 2), (20, true, 2), (22, true, 2), (23, true, 4), (24, true, 10), (26, true, 90), (27, true, 78), (28, true, 12), (29, true, 12), (34, true, 2), (35, true, 12), (36, true, 6), (38, true, 10), (39, true, 6), (41, true, 6), (42, true, 12), (43, true, 90), (44, true, 2), (46, true, 12), (47, true, 12), (48, true, 2), (50, true, 2), (51, true, 2), (52, true, 14), (54, true, 6), (55, true, 12), (56, true, 12), (57, true, 6), (60, true, 6), (61, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 14), (67, true, 12), (68, true, 6), (69, true, 2), (71, true, 6), (73, true, 12), (75, true, 6), (76, true, 12), (78, true, 2), (80, true, 2), (81, true, 14), (83, true, 2), (85, true, 2), (86, true, 14), (88, true, 2), (89, true, 14), (91, true, 10), (92, true, 4), (93, true, 1), (94, true, 5), (95, true, 90), (97, true, 90), (98, true, 12), (99, true, 12), (100, true, 90), (101, true, 24), (102, false, 78), (105, true, 12), (106, true, 102), (108, true, 10), (109, true, 24), (110, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse261_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf523 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse261)
    (cert := [(0, true, 22), (1, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 1), (14, true, 1), (15, true, 1), (17, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (25, true, 4), (26, true, 60), (27, true, 20), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 40), (36, true, 1), (37, true, 38), (39, true, 1), (40, true, 1), (42, true, 2), (43, true, 22), (45, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (53, true, 4), (54, true, 1), (58, true, 1), (59, true, 1), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (66, true, 4), (67, true, 2), (68, true, 1), (70, true, 2), (71, true, 1), (72, true, 1), (74, true, 1), (76, true, 1), (77, true, 2), (78, true, 2), (79, true, 2), (82, true, 4), (83, true, 2), (84, true, 2), (87, true, 4), (88, true, 2), (89, true, 4), (90, true, 4), (93, true, 1), (95, true, 20), (96, true, 2), (97, true, 22), (98, true, 2), (99, true, 2), (100, true, 60), (101, true, 4), (102, false, 20), (103, true, 2), (104, true, 4), (105, true, 40), (106, true, 24), (107, true, 2), (110, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse261_subset r hr


end ProofLab.Erdos1011N41
