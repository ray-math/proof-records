import ProofLab.Erdos1011N41S10A6L5StarR253J101T3Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse17)
    (cert := [(0, true, 5), (1, true, 2), (2, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (13, true, 2), (15, true, 2), (17, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (24, true, 1), (25, true, 1), (26, true, 5), (28, true, 5), (29, true, 2), (31, true, 2), (32, true, 1), (33, true, 5), (34, true, 5), (35, true, 5), (36, true, 1), (37, true, 2), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 3), (52, true, 2), (53, true, 2), (55, true, 2), (56, true, 4), (58, true, 1), (60, true, 1), (61, true, 2), (62, true, 1), (63, true, 5), (64, true, 2), (65, true, 5), (66, true, 2), (67, true, 2), (68, true, 5), (70, true, 5), (72, false, 5), (73, false, 2), (74, true, 2), (76, true, 5), (77, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse17_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse17)
    (cert := [(0, true, 12), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 2), (7, true, 1), (8, true, 2), (9, true, 1), (10, true, 2), (11, true, 2), (12, true, 1), (14, true, 2), (15, true, 2), (16, true, 1), (18, true, 1), (21, true, 2), (22, true, 1), (23, true, 1), (25, true, 1), (27, true, 10), (30, true, 2), (32, true, 1), (36, true, 1), (38, true, 1), (39, true, 2), (40, true, 1), (42, true, 2), (43, true, 1), (44, true, 10), (45, true, 12), (46, true, 12), (47, true, 12), (48, true, 12), (49, true, 2), (50, true, 2), (51, true, 10), (52, true, 2), (53, true, 2), (54, true, 2), (57, true, 4), (58, true, 1), (59, true, 1), (61, true, 2), (62, true, 1), (63, true, 12), (64, true, 2), (65, true, 12), (66, true, 2), (69, true, 10), (72, false, 12), (73, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse17_subset r hr


end ProofLab.Erdos1011N41
