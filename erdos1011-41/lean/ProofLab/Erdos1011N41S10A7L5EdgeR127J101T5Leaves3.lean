import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T5Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t5_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse3)
    (cert := [(0, true, 248), (1, true, 8), (4, true, 248), (7, true, 232), (8, true, 232), (9, true, 8), (10, true, 4200), (11, true, 240), (12, true, 240), (13, true, 360), (14, true, 248), (15, true, 248), (16, true, 248), (17, true, 4208), (18, true, 248), (19, true, 248), (20, true, 248), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 8), (31, true, 8), (32, true, 8), (33, true, 8), (34, true, 8), (35, true, 123), (37, true, 123), (38, true, 8), (39, true, 123), (40, true, 8), (41, true, 8), (43, true, 120), (44, true, 240), (45, true, 240), (46, true, 8), (47, true, 8), (48, true, 3736), (49, true, 3612), (50, true, 3960), (53, true, 8), (54, true, 8), (55, true, 123), (57, true, 123), (58, true, 8), (59, true, 123), (60, true, 8), (61, true, 8), (63, true, 600), (64, true, 8), (65, true, 117), (67, true, 6), (68, true, 123), (70, true, 8), (71, true, 123), (72, true, 8), (73, true, 8), (75, true, 600), (76, true, 8), (77, true, 117), (79, true, 240), (80, true, 124), (81, true, 242), (82, true, 240), (83, true, 117), (84, true, 240), (85, true, 1), (86, true, 125), (87, true, 8), (88, true, 248), (89, true, 2), (90, true, 473), (92, true, 600), (93, true, 8), (95, true, 600), (96, true, 8), (97, true, 240), (98, true, 120), (99, true, 240), (102, true, 600), (104, true, 1200), (105, true, 8), (106, true, 123), (107, true, 177), (108, true, 232), (109, true, 240), (110, true, 4200), (111, true, 8), (112, true, 240), (113, true, 8), (114, false, 8), (115, true, 7348), (116, false, 3960)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t5_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse3)
    (cert := [(0, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 56), (21, true, 4), (22, true, 4), (23, true, 4), (35, true, 1), (36, true, 1), (39, true, 1), (42, true, 4), (43, true, 4), (51, true, 4), (52, true, 52), (55, true, 1), (56, true, 1), (59, true, 1), (62, true, 8), (66, true, 1), (69, true, 1), (71, true, 1), (74, true, 8), (77, true, 3), (78, true, 3), (79, true, 3), (82, true, 2), (83, true, 4), (84, true, 3), (88, true, 4), (89, true, 2), (90, true, 3), (91, true, 8), (94, true, 8), (99, true, 8), (100, true, 4), (101, true, 4), (103, true, 16), (106, true, 1), (107, true, 3), (108, true, 4), (109, true, 52), (111, true, 4), (116, true, 4), (117, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
