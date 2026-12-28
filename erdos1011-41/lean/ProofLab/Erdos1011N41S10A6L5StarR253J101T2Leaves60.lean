import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse60

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf120 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse60)
    (cert := [(0, true, 8), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 1), (14, true, 1), (15, true, 2), (17, true, 1), (19, true, 1), (20, true, 1), (21, true, 8), (22, true, 2), (24, true, 2), (26, true, 1), (28, true, 1), (30, true, 1), (31, true, 2), (33, true, 1), (34, true, 1), (35, true, 2), (36, true, 8), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (48, true, 2), (49, true, 2), (50, true, 10), (51, true, 2), (53, true, 2), (55, true, 4), (57, true, 1), (58, true, 1), (59, true, 2), (60, true, 1), (61, true, 10), (62, true, 2), (63, true, 10), (65, true, 2), (66, true, 2), (68, true, 8), (70, true, 2), (72, false, 2), (73, false, 10), (74, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse60_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf121 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse60)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (13, true, 1), (14, true, 1), (16, true, 2), (17, true, 1), (18, true, 1), (20, true, 1), (22, true, 2), (23, true, 8), (25, true, 2), (26, true, 1), (27, true, 1), (29, true, 1), (32, true, 2), (33, true, 1), (34, true, 1), (35, true, 2), (37, true, 2), (38, true, 2), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 10), (43, true, 8), (48, true, 2), (52, true, 2), (53, true, 2), (54, true, 8), (56, true, 4), (57, true, 1), (58, true, 1), (59, true, 2), (60, true, 1), (61, true, 2), (63, true, 10), (64, true, 10), (65, true, 10), (66, true, 2), (70, true, 2), (71, true, 8), (72, false, 10), (73, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse60_subset r hr


end ProofLab.Erdos1011N41
