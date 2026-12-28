import ProofLab.Erdos1011N41S10A6L5StarR253J101T4Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t4_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t4_sparse6)
    (cert := [(0, true, 9), (2, true, 9), (4, true, 9), (5, true, 9), (7, true, 8), (8, true, 9), (9, true, 9), (10, true, 9), (11, true, 9), (12, true, 1), (14, true, 9), (15, true, 5), (17, true, 2), (18, true, 3), (19, true, 1), (21, true, 9), (22, true, 1), (23, true, 4), (24, true, 4), (25, true, 1), (26, true, 5), (28, true, 9), (30, true, 9), (31, true, 9), (32, true, 9), (34, true, 44), (37, true, 10), (38, true, 5), (42, true, 2), (43, true, 3), (45, true, 9), (46, true, 6), (48, true, 5), (49, true, 2), (50, true, 4), (51, true, 9), (53, true, 1), (54, true, 9), (56, true, 10), (58, true, 10), (59, true, 9), (60, true, 1), (62, true, 10), (63, true, 7), (65, true, 13), (66, true, 5), (67, true, 9), (68, true, 6), (69, true, 5), (71, true, 9), (72, true, 9), (73, true, 9), (74, true, 1), (75, true, 9), (77, true, 9), (79, true, 18), (80, true, 9), (81, false, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t4_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t4_sparse6)
    (cert := [(1, true, 12), (2, true, 12), (3, true, 12), (5, true, 12), (6, true, 10), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (13, true, 12), (14, true, 12), (16, true, 6), (17, true, 6), (20, true, 2), (23, true, 6), (24, true, 6), (27, true, 6), (28, true, 10), (29, true, 12), (30, true, 12), (31, true, 24), (32, true, 12), (33, true, 12), (35, true, 12), (36, true, 2), (39, true, 6), (40, true, 12), (41, true, 6), (44, true, 12), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 6), (52, true, 6), (54, true, 2), (55, true, 2), (57, true, 2), (59, true, 2), (61, true, 2), (63, true, 8), (64, true, 6), (66, true, 6), (67, true, 18), (69, true, 1), (70, true, 5), (71, true, 12), (73, true, 2), (74, true, 12), (75, true, 12), (76, true, 12), (77, true, 22), (79, true, 36), (80, true, 24), (81, true, 12), (83, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse6_subset r hr


end ProofLab.Erdos1011N41
