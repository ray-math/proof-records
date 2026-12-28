import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse253

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf506 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse253)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 4), (6, true, 6), (7, true, 34), (8, true, 36), (9, true, 6), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 2), (17, true, 4), (18, true, 4), (19, true, 2), (20, true, 6), (21, true, 6), (22, true, 6), (25, true, 6), (27, true, 6), (28, true, 14), (30, true, 30), (31, true, 30), (33, true, 162), (35, true, 6), (36, true, 52), (38, true, 8), (39, true, 8), (41, true, 8), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 14), (46, true, 6), (47, true, 2), (48, true, 6), (49, true, 2), (51, true, 8), (52, true, 6), (53, true, 6), (55, true, 6), (56, true, 58), (57, true, 6), (58, true, 66), (59, true, 6), (60, true, 168), (61, true, 6), (62, true, 6), (63, true, 14), (64, true, 16), (65, true, 6), (66, true, 16), (67, true, 8), (69, true, 16), (70, true, 6), (71, true, 2), (72, true, 6), (73, true, 6), (74, true, 14), (75, true, 6), (76, true, 6), (77, true, 14), (79, true, 6), (80, true, 14), (81, true, 14), (82, true, 3), (83, true, 1), (84, true, 6), (85, true, 168), (86, true, 6), (89, false, 162), (92, false, 6), (93, true, 310), (95, false, 30), (96, false, 52), (97, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse253_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf507 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse253)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 88), (8, true, 22), (9, true, 88), (13, true, 16), (14, true, 16), (16, true, 22), (17, true, 22), (20, true, 22), (21, true, 16), (23, true, 6), (24, true, 10), (25, true, 14), (26, true, 2), (27, true, 16), (28, true, 32), (29, true, 6), (32, true, 88), (33, true, 438), (34, true, 66), (35, true, 16), (36, true, 110), (37, true, 22), (39, true, 22), (40, true, 22), (42, true, 16), (43, true, 16), (44, true, 16), (45, true, 38), (46, true, 22), (48, true, 22), (50, true, 22), (52, true, 16), (53, true, 16), (54, true, 66), (55, true, 22), (56, true, 132), (57, true, 22), (58, true, 22), (59, true, 88), (60, true, 592), (61, true, 88), (62, true, 16), (63, true, 38), (64, true, 44), (65, true, 16), (66, true, 44), (67, true, 22), (68, true, 44), (70, true, 22), (72, true, 16), (73, true, 16), (74, true, 38), (75, true, 16), (76, true, 16), (77, true, 38), (78, true, 4), (79, true, 12), (80, true, 38), (81, true, 38), (82, true, 8), (83, true, 3), (84, true, 22), (85, true, 460), (86, true, 22), (89, false, 438), (90, false, 66), (92, false, 16), (93, true, 950), (94, false, 66), (96, false, 110), (97, true, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse253_subset r hr


end ProofLab.Erdos1011N41
