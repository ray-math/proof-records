import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse62

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf124 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse62)
    (cert := [(3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (18, true, 6), (20, true, 8), (21, true, 2), (22, true, 2), (23, true, 2), (26, true, 2), (27, true, 4), (29, true, 2), (30, true, 4), (34, true, 2), (35, true, 2), (36, true, 2), (38, true, 2), (40, true, 2), (41, true, 2), (43, true, 2), (44, true, 2), (46, true, 2), (48, true, 2), (50, true, 1), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 8), (58, true, 2), (59, true, 2), (61, true, 8), (63, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse62_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf125 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse62)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 10), (10, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (20, true, 10), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 8), (25, true, 2), (28, true, 4), (29, true, 2), (31, true, 4), (32, true, 8), (33, true, 8), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 18), (38, true, 18), (39, true, 16), (40, true, 2), (42, true, 2), (43, true, 2), (45, true, 2), (47, true, 2), (49, true, 2), (50, true, 1), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 10), (58, true, 2), (59, true, 2), (61, true, 58), (62, true, 8), (64, false, 8), (65, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse62_subset r hr


end ProofLab.Erdos1011N41
