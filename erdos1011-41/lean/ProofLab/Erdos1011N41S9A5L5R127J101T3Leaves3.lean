import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse3)
    (cert := [(1, true, 250), (2, true, 210), (3, true, 10), (5, true, 230), (7, true, 10), (8, true, 250), (9, true, 250), (10, true, 240), (11, true, 40), (13, true, 100), (14, true, 120), (15, true, 120), (16, true, 120), (17, true, 100), (18, true, 40), (19, true, 140), (21, true, 10), (23, true, 10), (24, true, 250), (25, true, 120), (26, true, 2180), (27, true, 120), (31, true, 120), (32, true, 250), (33, true, 140), (34, true, 140), (36, true, 140), (37, true, 140), (38, true, 390), (39, true, 10), (41, true, 10), (42, true, 146), (43, true, 146), (44, true, 78), (45, true, 140), (46, true, 146), (47, true, 146), (48, true, 78), (49, true, 16), (50, true, 256), (52, true, 130), (53, true, 130), (54, true, 110), (55, true, 240), (56, true, 140), (59, true, 140), (60, true, 390), (61, true, 10), (63, true, 10), (64, true, 110), (65, true, 30), (67, true, 140), (68, true, 390), (69, true, 10), (71, true, 10), (72, true, 140), (75, true, 60), (76, true, 220), (77, true, 110), (79, true, 10), (80, true, 390), (82, true, 10), (83, true, 10), (85, true, 10), (86, true, 110), (87, true, 5), (89, true, 250), (90, true, 150), (91, true, 20), (92, true, 250), (93, true, 250), (94, false, 140), (96, false, 390), (100, true, 250), (101, false, 2180), (102, false, 140), (105, true, 250)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse3)
    (cert := [(0, true, 106), (3, true, 106), (4, true, 82), (5, true, 94), (6, true, 18), (7, true, 12), (8, true, 106), (9, true, 88), (10, true, 94), (12, true, 74), (14, true, 38), (15, true, 38), (16, true, 38), (17, true, 74), (19, true, 26), (20, true, 48), (22, true, 6), (23, true, 6), (25, true, 38), (26, true, 1076), (27, true, 38), (28, true, 106), (29, true, 106), (30, true, 6), (31, true, 38), (33, true, 74), (34, true, 74), (35, true, 42), (36, true, 32), (37, true, 74), (38, true, 180), (40, true, 6), (41, true, 6), (42, true, 68), (43, true, 68), (44, true, 8), (45, true, 74), (46, true, 68), (47, true, 62), (48, true, 14), (51, true, 76), (52, true, 68), (53, true, 68), (54, true, 8), (55, true, 76), (57, true, 10), (58, true, 64), (59, true, 74), (60, true, 180), (62, true, 6), (63, true, 6), (66, true, 74), (67, true, 74), (68, true, 180), (70, true, 6), (71, true, 6), (72, true, 22), (73, true, 52), (74, true, 106), (75, true, 74), (78, true, 6), (80, true, 180), (81, true, 6), (84, true, 6), (85, true, 6), (86, true, 32), (87, true, 15), (88, true, 32), (89, true, 106), (90, true, 24), (91, true, 12), (92, true, 106), (93, true, 106), (94, false, 74), (96, false, 180), (101, false, 1076), (102, false, 74), (103, true, 218)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
