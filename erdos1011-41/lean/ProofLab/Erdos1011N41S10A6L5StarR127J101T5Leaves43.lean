import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse43

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf86 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse43)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (10, true, 14), (12, true, 14), (13, true, 14), (14, true, 6), (15, true, 4), (17, true, 10), (18, true, 7), (20, true, 7), (21, true, 7), (22, true, 6), (24, true, 4), (25, true, 6), (26, true, 4), (27, true, 8), (28, true, 2), (29, true, 10), (32, true, 14), (33, true, 10), (34, true, 46), (35, true, 14), (36, true, 14), (37, true, 60), (38, true, 262), (42, true, 10), (43, true, 7), (44, true, 7), (45, true, 7), (46, true, 10), (48, true, 10), (50, true, 10), (52, true, 10), (54, true, 24), (55, true, 7), (56, true, 7), (59, true, 7), (60, true, 10), (62, true, 10), (64, true, 10), (66, true, 10), (68, true, 24), (70, true, 14), (71, true, 7), (73, true, 10), (74, true, 7), (76, true, 7), (77, true, 7), (79, true, 7), (80, true, 14), (83, true, 10), (84, true, 10), (85, true, 4), (86, true, 20), (88, true, 10), (90, true, 10), (92, true, 24), (95, true, 10), (97, true, 24), (99, true, 24), (101, true, 5), (102, true, 2), (103, true, 14), (104, true, 14), (105, true, 60), (106, true, 14), (107, true, 14), (108, false, 46), (110, true, 88), (112, false, 262)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse43_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf87 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse43)
    (cert := [(0, true, 112), (1, true, 112), (2, true, 112), (3, true, 112), (4, true, 112), (5, true, 112), (7, true, 112), (8, true, 112), (9, true, 88), (11, true, 112), (14, true, 16), (15, true, 32), (16, true, 48), (19, true, 63), (20, true, 63), (21, true, 63), (22, true, 16), (23, true, 32), (25, true, 48), (27, true, 48), (29, true, 48), (30, true, 48), (31, true, 112), (34, true, 704), (35, true, 112), (36, true, 112), (37, true, 816), (39, true, 928), (40, true, 816), (41, true, 48), (43, true, 63), (44, true, 63), (45, true, 63), (46, true, 48), (47, true, 48), (49, true, 48), (51, true, 48), (53, true, 160), (55, true, 63), (56, true, 49), (57, true, 14), (58, true, 28), (59, true, 35), (60, true, 48), (61, true, 48), (63, true, 48), (65, true, 48), (67, true, 160), (69, true, 49), (70, true, 112), (71, true, 14), (72, true, 48), (74, true, 35), (75, true, 7), (76, true, 98), (77, true, 35), (78, true, 14), (79, true, 49), (80, true, 84), (81, true, 42), (82, true, 14), (83, true, 48), (84, true, 48), (85, true, 160), (87, true, 48), (89, true, 48), (91, true, 160), (93, true, 24), (94, true, 24), (96, true, 160), (98, true, 160), (100, true, 7), (101, true, 24), (102, true, 25), (103, true, 112), (104, true, 928), (105, true, 816), (107, true, 112), (108, false, 704), (110, true, 1040), (111, false, 816), (112, true, 928)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse43_subset r hr


end ProofLab.Erdos1011N41
