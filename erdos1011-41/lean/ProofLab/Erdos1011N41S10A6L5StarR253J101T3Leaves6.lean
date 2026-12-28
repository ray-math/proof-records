import ProofLab.Erdos1011N41S10A6L5StarR253J101T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1476, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1476, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse6)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (12, true, 2), (13, true, 5), (15, true, 5), (17, true, 2), (18, true, 2), (20, true, 10), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 4), (26, true, 8), (28, true, 5), (30, true, 5), (31, true, 5), (32, true, 72), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 12), (40, true, 5), (41, true, 2), (43, true, 5), (45, true, 5), (46, true, 10), (48, true, 5), (49, true, 5), (50, true, 5), (51, true, 5), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 12), (56, true, 10), (58, true, 82), (59, true, 10), (60, true, 2), (61, true, 2), (63, true, 2), (64, true, 12), (65, true, 2), (66, true, 12), (67, true, 4), (68, true, 8), (69, true, 8), (70, true, 4), (71, true, 22), (72, true, 5), (73, true, 5), (74, true, 5), (75, true, 5), (76, true, 2), (77, true, 3), (78, true, 82), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 8), (85, true, 10), (87, false, 72), (90, true, 102), (94, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1476, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1416, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1476, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1416, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse6)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (10, true, 10), (11, true, 2), (14, true, 5), (15, true, 5), (16, true, 10), (17, true, 2), (19, true, 2), (21, true, 2), (22, true, 2), (24, true, 2), (25, true, 6), (27, true, 6), (29, true, 5), (30, true, 5), (31, true, 5), (32, true, 72), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 12), (39, true, 5), (41, true, 2), (42, true, 5), (44, true, 10), (47, true, 5), (48, true, 5), (49, true, 5), (50, true, 5), (51, true, 5), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 12), (56, true, 10), (57, true, 10), (58, true, 72), (59, true, 10), (60, true, 2), (61, true, 2), (62, true, 2), (64, true, 12), (65, true, 2), (66, true, 12), (67, true, 4), (68, true, 8), (69, true, 6), (70, true, 6), (71, true, 22), (72, true, 5), (73, true, 5), (75, true, 10), (76, true, 2), (77, true, 3), (78, true, 80), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (87, false, 72), (90, true, 102), (95, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse6_subset r hr


end ProofLab.Erdos1011N41
