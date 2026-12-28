import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse139

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf278 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse139)
    (cert := [(0, true, 110), (1, true, 40), (3, true, 110), (4, true, 110), (7, true, 70), (9, true, 110), (10, true, 110), (11, true, 110), (14, true, 110), (15, true, 110), (17, true, 40), (18, true, 30), (20, true, 70), (22, true, 110), (23, true, 110), (26, true, 110), (28, true, 60), (29, true, 10), (30, true, 40), (32, true, 20), (33, true, 10), (35, true, 70), (36, true, 30), (38, true, 40), (39, true, 110), (40, true, 660), (42, true, 110), (43, true, 700), (46, true, 70), (47, true, 110), (49, true, 110), (51, true, 88), (52, true, 22), (54, true, 70), (56, true, 70), (58, true, 70), (60, true, 70), (61, true, 110), (62, true, 22), (64, true, 88), (65, true, 22), (66, true, 44), (67, true, 44), (68, true, 70), (70, true, 70), (72, true, 70), (74, true, 70), (75, true, 220), (76, true, 70), (78, true, 88), (79, true, 110), (80, true, 22), (81, true, 110), (82, true, 22), (83, true, 132), (84, true, 110), (87, true, 110), (89, true, 70), (91, true, 40), (92, true, 30), (94, true, 70), (96, true, 70), (98, true, 70), (99, true, 15), (100, true, 40), (103, true, 110), (104, true, 110), (105, true, 110), (106, true, 110), (107, true, 110), (108, true, 110), (109, false, 660), (111, true, 110), (112, false, 700)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse139_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf279 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse139)
    (cert := [(1, true, 1), (2, true, 17), (3, true, 25), (4, true, 25), (5, true, 25), (6, true, 25), (8, true, 2), (9, true, 17), (11, true, 25), (12, true, 4), (13, true, 16), (14, true, 25), (15, true, 25), (16, true, 5), (18, true, 8), (19, true, 7), (20, true, 1), (21, true, 24), (22, true, 6), (23, true, 21), (24, true, 9), (25, true, 20), (27, true, 10), (29, true, 8), (31, true, 6), (33, true, 2), (34, true, 1), (35, true, 7), (37, true, 8), (39, true, 25), (40, true, 147), (41, true, 95), (42, true, 25), (44, true, 25), (45, true, 8), (47, true, 30), (48, true, 30), (50, true, 5), (51, true, 25), (53, true, 8), (55, true, 8), (57, true, 8), (59, true, 8), (61, true, 30), (63, true, 30), (65, true, 25), (67, true, 5), (68, true, 8), (69, true, 8), (71, true, 8), (73, true, 8), (75, true, 60), (77, true, 8), (79, true, 60), (81, true, 30), (84, true, 15), (85, true, 25), (86, true, 20), (87, true, 25), (88, true, 5), (89, true, 8), (90, true, 7), (92, true, 1), (93, true, 8), (95, true, 8), (97, true, 8), (100, true, 8), (101, true, 7), (102, true, 25), (103, true, 25), (106, true, 25), (107, true, 25), (108, true, 25), (109, false, 147), (111, true, 25), (112, true, 25), (113, false, 95)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse139_subset r hr


end ProofLab.Erdos1011N41
