import ProofLab.Erdos1011N41S10A6L5StarR253J101T3Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1004, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1004, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse20)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (21, true, 2), (22, true, 2), (26, true, 2), (27, true, 7), (28, true, 7), (29, true, 7), (30, true, 2), (32, true, 4), (33, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (43, true, 5), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (52, true, 4), (53, true, 7), (61, true, 1), (62, true, 1), (63, true, 2), (64, true, 1), (65, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (75, true, 13), (77, true, 21), (81, true, 6), (82, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse20_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1004, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1004, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse20)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 12), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (22, true, 2), (23, true, 12), (24, true, 2), (25, true, 2), (30, true, 2), (31, true, 4), (34, true, 2), (35, true, 4), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (44, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (54, true, 14), (55, true, 12), (56, true, 14), (57, true, 12), (58, true, 14), (59, true, 14), (60, true, 12), (63, true, 2), (64, true, 1), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (74, true, 2), (75, true, 10), (79, true, 12), (81, true, 4), (82, true, 80), (83, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse20_subset r hr


end ProofLab.Erdos1011N41
