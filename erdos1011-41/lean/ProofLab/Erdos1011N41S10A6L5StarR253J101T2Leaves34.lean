import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse34

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf68 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 10), (6, true, 2), (7, true, 2), (8, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (23, true, 2), (24, true, 4), (26, true, 2), (27, true, 8), (28, true, 2), (29, true, 4), (30, true, 2), (33, true, 2), (34, true, 4), (38, true, 2), (40, true, 2), (41, true, 2), (43, true, 2), (45, true, 4), (46, true, 2), (48, true, 2), (49, true, 2), (51, true, 2), (53, true, 2), (54, true, 4), (55, true, 2), (61, true, 4), (63, true, 2), (67, true, 2), (68, true, 1), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (74, false, 8), (75, true, 4), (76, true, 8), (78, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34)
    (cert := [(2, true, 9), (3, true, 9), (5, true, 108), (8, true, 9), (9, true, 9), (10, true, 9), (12, true, 9), (14, true, 14), (15, true, 4), (16, true, 18), (18, true, 9), (19, true, 9), (21, true, 4), (22, true, 14), (23, true, 18), (24, true, 162), (25, true, 63), (27, true, 99), (28, true, 9), (31, true, 9), (32, true, 9), (33, true, 18), (35, true, 18), (36, true, 14), (37, true, 4), (39, true, 35), (41, true, 1), (42, true, 9), (43, true, 9), (44, true, 36), (47, true, 18), (48, true, 18), (49, true, 9), (50, true, 9), (51, true, 9), (52, true, 9), (53, true, 18), (54, true, 36), (56, true, 4), (57, true, 14), (58, true, 14), (59, true, 6), (60, true, 6), (61, true, 10), (62, true, 5), (64, true, 14), (65, true, 9), (66, true, 18), (68, true, 9), (69, true, 9), (70, true, 9), (71, true, 9), (72, true, 9), (73, true, 9), (74, false, 99), (75, true, 162), (76, true, 9), (77, true, 18), (79, false, 81)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_subset r hr


end ProofLab.Erdos1011N41
