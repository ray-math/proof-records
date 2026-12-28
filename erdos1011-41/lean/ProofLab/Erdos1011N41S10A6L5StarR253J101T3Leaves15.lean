import ProofLab.Erdos1011N41S10A6L5StarR253J101T3Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse15)
    (cert := [(0, true, 62), (1, true, 46), (2, true, 46), (3, true, 46), (4, true, 44), (5, true, 2), (6, true, 46), (7, true, 46), (8, true, 46), (9, true, 44), (10, true, 2), (11, true, 46), (12, true, 24), (13, true, 24), (14, true, 46), (15, true, 20), (16, true, 4), (17, true, 24), (19, true, 24), (20, true, 46), (21, true, 62), (22, true, 62), (23, true, 46), (24, true, 46), (25, true, 16), (27, true, 46), (28, true, 24), (30, true, 24), (31, true, 2), (32, true, 22), (33, true, 46), (34, true, 18), (35, true, 6), (36, true, 20), (37, true, 22), (38, true, 28), (39, true, 16), (46, true, 46), (47, true, 16), (48, true, 30), (49, true, 62), (51, true, 30), (53, true, 24), (55, true, 40), (56, true, 22), (57, true, 8), (58, true, 2), (59, true, 2), (60, true, 1), (61, true, 22), (62, true, 46), (63, true, 62), (64, true, 2), (65, true, 62), (66, true, 46), (67, true, 46), (68, true, 62), (69, true, 62), (70, true, 16), (71, false, 46), (72, false, 62), (73, true, 92), (75, false, 46)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse15_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse15)
    (cert := [(0, true, 8), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 2), (15, true, 1), (18, true, 1), (19, true, 1), (22, true, 6), (23, true, 2), (26, true, 2), (28, true, 1), (29, true, 1), (32, true, 1), (33, true, 2), (34, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 6), (40, true, 8), (41, true, 8), (42, true, 2), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 2), (47, true, 2), (50, true, 4), (52, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (61, true, 1), (62, true, 2), (63, true, 8), (65, true, 8), (66, true, 2), (69, true, 6), (71, false, 2), (72, false, 8), (73, true, 2), (75, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse15_subset r hr


end ProofLab.Erdos1011N41
