import ProofLab.Erdos1011N41S10A5L5R253J101T5Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t5_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t5_sparse10)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 2), (7, true, 1), (8, true, 2), (9, true, 1), (11, true, 2), (12, true, 2), (13, true, 1), (14, true, 1), (15, true, 1), (17, true, 2), (19, true, 1), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 1), (34, true, 1), (35, true, 2), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 2), (42, true, 1), (44, true, 2), (46, true, 1), (47, true, 2), (48, true, 2), (50, true, 2), (53, true, 2), (54, true, 2), (55, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (69, false, 2), (73, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse10_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t5_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t5_sparse10)
    (cert := [(1, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 2), (12, true, 2), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 2), (18, true, 1), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (33, true, 1), (34, true, 1), (36, true, 2), (37, true, 1), (39, true, 1), (40, true, 1), (41, true, 2), (43, true, 1), (44, true, 2), (45, true, 1), (47, true, 2), (49, true, 2), (51, true, 2), (52, true, 2), (54, true, 2), (56, true, 1), (57, true, 1), (59, true, 2), (61, true, 1), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (72, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse10_subset r hr


end ProofLab.Erdos1011N41
