import ProofLab.Erdos1011N41S10A5L5R239J101T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 ++ [⟨[(1004, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(582, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 ++ [⟨[(1004, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(582, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t2_sparse5)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 14), (4, true, 8), (5, true, 22), (8, true, 22), (9, true, 22), (10, true, 14), (12, true, 22), (13, true, 22), (15, true, 22), (16, true, 8), (17, true, 8), (20, true, 22), (25, true, 44), (26, true, 22), (27, true, 22), (28, true, 66), (29, true, 66), (30, true, 66), (31, true, 66), (32, true, 22), (34, true, 22), (35, true, 4), (36, true, 4), (38, true, 2), (39, true, 6), (41, true, 22), (43, true, 22), (44, true, 8), (45, true, 14), (46, true, 22), (47, true, 22), (50, true, 8), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 6), (56, true, 2), (58, true, 8), (60, true, 8), (62, true, 22), (64, true, 44), (69, true, 22), (71, true, 4), (73, true, 7), (74, true, 22), (75, true, 22), (76, true, 22), (77, true, 22), (78, true, 66), (79, true, 8), (82, false, 44), (84, true, 22), (85, true, 308)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 ++ [⟨[(1004, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 ++ [⟨[(1004, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t2_sparse5)
    (cert := [(0, true, 198), (3, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (8, true, 198), (11, true, 198), (12, true, 198), (13, true, 198), (14, true, 198), (16, true, 90), (18, true, 90), (19, true, 88), (20, true, 110), (21, true, 198), (22, true, 198), (23, true, 198), (24, true, 198), (33, true, 198), (35, true, 36), (37, true, 54), (38, true, 36), (39, true, 54), (40, true, 176), (41, true, 22), (42, true, 44), (43, true, 154), (44, true, 198), (48, true, 242), (49, true, 154), (50, true, 90), (51, true, 90), (53, true, 90), (54, true, 90), (55, true, 18), (56, true, 72), (57, true, 90), (59, true, 18), (60, true, 72), (61, true, 132), (62, true, 66), (63, true, 220), (65, true, 176), (66, true, 44), (67, true, 44), (68, true, 44), (69, true, 66), (70, true, 88), (72, true, 90), (73, true, 9), (74, true, 198), (75, true, 198), (76, true, 198), (78, true, 198), (79, true, 198), (83, true, 792)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_subset r hr


end ProofLab.Erdos1011N41
