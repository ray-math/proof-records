import ProofLab.Erdos1011N41S10A6L5StarR127J101T7Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t7_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t7_sparse3)
    (cert := [(0, true, 117), (1, true, 117), (2, true, 117), (3, true, 117), (4, true, 117), (5, true, 117), (6, true, 117), (7, true, 117), (8, true, 13), (9, true, 117), (10, true, 25), (11, true, 92), (13, true, 25), (14, true, 8), (15, true, 17), (16, true, 13), (17, true, 52), (18, true, 65), (19, true, 65), (20, true, 25), (21, true, 4), (22, true, 21), (23, true, 25), (24, true, 25), (25, true, 46), (26, true, 109), (29, true, 117), (30, true, 1142), (31, true, 1025), (33, true, 117), (34, true, 117), (35, true, 25), (36, true, 65), (37, true, 65), (38, true, 52), (39, true, 13), (40, true, 25), (41, true, 25), (42, true, 25), (43, true, 25), (44, true, 155), (46, true, 65), (47, true, 65), (48, true, 65), (49, true, 25), (50, true, 25), (51, true, 25), (52, true, 25), (53, true, 155), (55, true, 39), (57, true, 104), (58, true, 52), (59, true, 25), (60, true, 52), (61, true, 117), (62, true, 26), (64, true, 52), (65, true, 117), (66, true, 26), (68, true, 25), (69, true, 25), (72, true, 155), (73, true, 25), (74, true, 25), (77, true, 155), (78, true, 25), (79, true, 67), (80, true, 88), (83, true, 155), (86, true, 25), (87, true, 40), (88, true, 117), (89, true, 117), (90, true, 1142), (91, true, 117), (97, true, 1259), (98, true, 234), (99, false, 1025)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t7_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t7_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t7_sparse3)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 4), (11, true, 18), (12, true, 18), (16, true, 4), (17, true, 7), (18, true, 11), (19, true, 11), (26, true, 10), (27, true, 12), (28, true, 64), (29, true, 18), (30, true, 18), (32, true, 82), (33, true, 18), (34, true, 18), (36, true, 11), (37, true, 11), (38, true, 7), (39, true, 4), (45, true, 22), (46, true, 11), (47, true, 11), (48, true, 11), (54, true, 22), (55, true, 3), (56, true, 18), (57, true, 6), (58, true, 6), (60, true, 7), (61, true, 18), (63, true, 8), (64, true, 7), (65, true, 18), (66, true, 7), (67, true, 1), (70, true, 18), (71, true, 4), (75, true, 18), (76, true, 4), (79, true, 18), (81, true, 2), (82, true, 2), (84, true, 6), (85, true, 16), (87, true, 11), (88, true, 18), (89, true, 82), (90, true, 18), (91, true, 18), (92, false, 64), (97, true, 36), (98, true, 36), (99, true, 82)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t7_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
