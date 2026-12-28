import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse42

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf84 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse42)
    (cert := [(0, true, 39), (1, true, 39), (2, true, 39), (3, true, 39), (4, true, 39), (5, true, 39), (6, true, 39), (7, true, 13), (8, true, 39), (9, true, 39), (10, true, 3), (12, true, 45), (13, true, 9), (14, true, 39), (16, true, 39), (17, true, 13), (18, true, 39), (20, true, 13), (21, true, 39), (22, true, 13), (24, true, 48), (25, true, 9), (26, true, 39), (28, true, 48), (31, true, 48), (35, true, 100), (36, true, 980), (37, true, 39), (38, true, 1552), (39, true, 39), (40, true, 39), (41, true, 39), (42, true, 48), (44, true, 52), (46, true, 52), (48, true, 52), (49, true, 533), (53, true, 48), (54, true, 48), (56, true, 48), (57, true, 48), (58, true, 100), (59, true, 39), (61, true, 13), (62, true, 39), (63, true, 13), (64, true, 39), (65, true, 13), (66, true, 48), (67, true, 48), (68, true, 30), (69, true, 18), (70, true, 48), (71, true, 100), (74, true, 104), (75, true, 48), (77, true, 104), (79, true, 52), (82, true, 104), (83, true, 52), (85, true, 48), (86, true, 48), (87, true, 100), (88, true, 27), (90, true, 21), (91, true, 48), (92, true, 100), (93, true, 48), (97, true, 100), (98, true, 100), (99, true, 24), (100, true, 2), (103, true, 39), (104, true, 1019), (105, true, 39), (106, true, 39), (107, true, 39), (108, false, 980), (111, true, 1591), (112, true, 39), (113, true, 78), (114, false, 533)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse42_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf85 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse42)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (9, true, 26), (11, true, 8), (14, true, 6), (15, true, 2), (16, true, 13), (19, true, 13), (21, true, 13), (23, true, 8), (27, true, 8), (29, true, 8), (30, true, 8), (32, true, 4), (33, true, 18), (34, true, 12), (36, true, 224), (37, true, 26), (39, true, 26), (40, true, 26), (41, true, 26), (42, true, 8), (43, true, 13), (45, true, 13), (47, true, 13), (50, true, 26), (51, true, 250), (52, true, 26), (53, true, 8), (54, true, 8), (55, true, 8), (57, true, 8), (58, true, 34), (60, true, 13), (62, true, 13), (64, true, 13), (66, true, 8), (67, true, 8), (68, true, 8), (70, true, 8), (71, true, 34), (72, true, 13), (73, true, 26), (75, true, 8), (76, true, 13), (78, true, 26), (80, true, 13), (81, true, 26), (84, true, 8), (86, true, 8), (87, true, 34), (89, true, 6), (90, true, 2), (91, true, 8), (92, true, 34), (94, true, 8), (95, true, 10), (96, true, 24), (98, true, 34), (101, true, 8), (102, true, 5), (103, true, 26), (104, true, 250), (105, true, 26), (106, true, 26), (107, true, 26), (108, false, 224), (111, true, 26), (112, true, 26), (113, true, 52), (114, true, 302)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse42_subset r hr


end ProofLab.Erdos1011N41
