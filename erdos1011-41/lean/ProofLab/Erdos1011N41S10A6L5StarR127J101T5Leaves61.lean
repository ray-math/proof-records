import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse61

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf122 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse61)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 2), (6, true, 1), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 1), (13, true, 1), (14, true, 1), (15, true, 2), (17, true, 2), (18, true, 12), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 12), (26, true, 1), (27, true, 10), (30, true, 1), (31, true, 1), (32, true, 2), (34, true, 1), (35, true, 1), (36, true, 1), (38, true, 2), (39, true, 1), (40, true, 2), (42, true, 1), (43, true, 2), (45, true, 1), (46, true, 1), (47, true, 1), (51, true, 2), (54, true, 2), (56, true, 2), (59, true, 2), (64, true, 1), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (72, true, 4), (73, true, 16), (74, true, 2), (76, true, 14), (77, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse61_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf123 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse61)
    (cert := [(0, true, 112), (1, true, 112), (2, true, 112), (4, true, 112), (5, true, 112), (7, true, 112), (10, true, 35), (11, true, 28), (12, true, 14), (13, true, 49), (14, true, 63), (16, true, 96), (17, true, 112), (18, true, 112), (19, true, 112), (20, true, 112), (21, true, 112), (22, true, 112), (23, true, 112), (25, true, 14), (26, true, 49), (28, true, 112), (29, true, 112), (30, true, 63), (31, true, 63), (33, true, 96), (34, true, 63), (35, true, 63), (36, true, 63), (37, true, 96), (39, true, 63), (40, true, 112), (41, true, 21), (42, true, 42), (43, true, 112), (44, true, 14), (45, true, 35), (46, true, 49), (47, true, 49), (48, true, 42), (49, true, 14), (50, true, 16), (52, true, 16), (53, true, 64), (55, true, 96), (57, true, 80), (58, true, 16), (60, true, 16), (61, true, 48), (62, true, 32), (63, true, 7), (64, true, 33), (65, true, 16), (66, true, 112), (67, true, 112), (68, true, 112), (69, true, 112), (70, true, 112), (72, true, 224), (73, true, 336), (74, true, 112), (76, true, 112), (77, true, 224)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse61_subset r hr


end ProofLab.Erdos1011N41
