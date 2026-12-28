import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse8)
    (cert := [(0, true, 20), (1, true, 5), (2, true, 20), (3, true, 20), (5, true, 15), (8, true, 20), (9, true, 230), (10, true, 20), (11, true, 60), (12, true, 20), (13, true, 20), (20, true, 50), (21, true, 25), (22, true, 25), (24, true, 25), (25, true, 25), (26, true, 5), (27, true, 5), (32, true, 20), (33, true, 20), (34, true, 20), (35, true, 20), (36, true, 140), (37, true, 210), (38, true, 210), (39, true, 300), (43, true, 580), (44, true, 320), (46, true, 49), (47, true, 1), (49, true, 50), (51, true, 50), (57, true, 80), (58, true, 3), (59, true, 47), (60, true, 50), (63, true, 50), (68, true, 80), (69, true, 23), (70, true, 4), (71, true, 53), (72, true, 48), (73, true, 48), (77, true, 130), (79, true, 5), (80, true, 20), (81, true, 5), (83, true, 130), (85, true, 20), (89, true, 80), (92, true, 80), (94, true, 80), (96, true, 80), (98, true, 10), (100, true, 30), (101, true, 300), (102, true, 160), (103, true, 20), (104, true, 20), (105, true, 5), (106, false, 140), (108, false, 210), (109, false, 210), (111, false, 300), (114, true, 900)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse8)
    (cert := [(0, true, 117), (2, true, 117), (4, true, 117), (5, true, 117), (6, true, 117), (7, true, 117), (8, true, 117), (9, true, 117), (11, true, 13), (12, true, 83), (13, true, 34), (14, true, 83), (15, true, 34), (16, true, 17), (17, true, 17), (18, true, 34), (19, true, 13), (20, true, 52), (23, true, 65), (24, true, 65), (28, true, 34), (29, true, 34), (30, true, 34), (31, true, 34), (32, true, 32), (33, true, 83), (35, true, 49), (39, true, 1160), (40, true, 117), (41, true, 117), (42, true, 1277), (45, true, 34), (46, true, 65), (48, true, 65), (50, true, 52), (52, true, 13), (53, true, 34), (54, true, 34), (55, true, 34), (56, true, 34), (57, true, 164), (58, true, 65), (61, true, 65), (62, true, 65), (64, true, 34), (65, true, 34), (66, true, 34), (67, true, 34), (68, true, 164), (70, true, 39), (72, true, 104), (73, true, 52), (74, true, 34), (75, true, 52), (76, true, 117), (78, true, 26), (82, true, 52), (83, true, 117), (84, true, 26), (86, true, 34), (87, true, 34), (88, true, 164), (90, true, 34), (91, true, 34), (92, true, 164), (93, true, 34), (94, true, 164), (95, true, 66), (96, true, 83), (97, true, 15), (99, true, 34), (100, true, 31), (101, true, 1277), (102, true, 117), (103, true, 117), (104, true, 117), (111, false, 1160), (113, true, 1511)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
