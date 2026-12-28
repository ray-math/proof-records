import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse64

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf128 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64)
    (cert := [(0, true, 112), (1, true, 112), (2, true, 112), (3, true, 112), (4, true, 112), (5, true, 112), (6, true, 35), (7, true, 28), (8, true, 14), (9, true, 49), (10, true, 63), (11, true, 96), (12, true, 112), (13, true, 112), (14, true, 112), (15, true, 112), (16, true, 112), (17, true, 112), (18, true, 112), (19, true, 14), (20, true, 49), (21, true, 112), (22, true, 112), (23, true, 63), (24, true, 63), (25, true, 96), (26, true, 63), (27, true, 63), (28, true, 63), (29, true, 96), (30, true, 63), (31, true, 112), (32, true, 21), (33, true, 42), (34, true, 112), (35, true, 14), (36, true, 35), (37, true, 49), (38, true, 49), (39, true, 42), (40, true, 14), (41, true, 16), (42, true, 16), (43, true, 64), (44, true, 96), (45, true, 80), (46, true, 16), (47, true, 16), (48, true, 48), (49, true, 32), (50, true, 7), (51, true, 33), (52, true, 16), (53, true, 112), (54, true, 112), (55, true, 112), (56, true, 112), (57, true, 112), (59, true, 224), (60, true, 336), (61, true, 112), (63, true, 112), (64, true, 224)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_subset r hr


end ProofLab.Erdos1011N41
