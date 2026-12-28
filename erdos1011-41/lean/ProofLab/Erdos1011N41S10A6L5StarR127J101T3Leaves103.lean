import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse103

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf206 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse103)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 6), (8, true, 2), (9, true, 2), (10, true, 1), (11, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (22, true, 2), (24, true, 2), (26, true, 4), (29, true, 4), (30, true, 4), (32, true, 40), (33, true, 38), (34, true, 32), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 22), (40, true, 2), (41, true, 2), (43, true, 2), (44, true, 22), (47, true, 2), (49, true, 2), (50, true, 2), (52, true, 2), (53, true, 4), (55, true, 2), (56, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 1), (62, true, 1), (64, true, 2), (65, true, 4), (66, true, 2), (67, true, 2), (69, true, 2), (70, true, 4), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (77, true, 2), (78, true, 2), (79, true, 4), (80, true, 1), (81, true, 1), (82, true, 2), (83, true, 4), (84, true, 2), (86, true, 4), (88, true, 4), (89, true, 1), (91, true, 2), (92, true, 40), (93, true, 2), (96, false, 4), (97, false, 4), (99, true, 40), (100, false, 38), (102, true, 32), (103, true, 26), (104, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse103_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf207 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse103)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 6), (8, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (21, true, 2), (23, true, 2), (25, true, 2), (27, true, 4), (28, true, 38), (29, true, 4), (30, true, 4), (31, true, 2), (34, true, 48), (35, true, 24), (36, true, 2), (37, true, 2), (40, true, 2), (42, true, 2), (43, true, 2), (45, true, 2), (46, true, 22), (47, true, 2), (48, true, 22), (49, true, 2), (51, true, 2), (52, true, 2), (53, true, 4), (54, true, 2), (56, true, 2), (57, true, 2), (59, true, 2), (60, true, 2), (63, true, 2), (64, true, 2), (65, true, 4), (66, true, 2), (68, true, 2), (69, true, 2), (70, true, 4), (71, true, 2), (74, true, 4), (75, true, 2), (76, true, 2), (78, true, 2), (79, true, 4), (81, true, 2), (82, true, 2), (83, true, 4), (85, true, 2), (87, true, 4), (88, true, 4), (89, true, 1), (90, true, 2), (91, true, 40), (93, true, 2), (94, false, 38), (96, false, 4), (97, false, 4), (99, true, 2), (102, true, 72), (103, true, 2), (104, true, 24), (105, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse103_subset r hr


end ProofLab.Erdos1011N41
