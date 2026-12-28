import ProofLab.Erdos1011N41S10A6L5StarR253J101T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1476, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1416, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1477, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1476, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1416, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1477, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse7)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 1), (14, true, 1), (17, true, 2), (18, true, 2), (20, true, 2), (22, true, 1), (23, true, 1), (26, true, 1), (27, true, 8), (28, true, 2), (30, true, 1), (32, true, 1), (36, true, 1), (37, true, 2), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (43, true, 2), (44, true, 2), (45, true, 1), (46, true, 1), (47, true, 2), (48, true, 8), (50, true, 2), (51, true, 2), (52, true, 2), (55, true, 2), (56, true, 4), (57, true, 1), (59, true, 1), (61, true, 2), (62, true, 1), (63, true, 10), (65, true, 2), (66, true, 2), (67, true, 2), (70, true, 4), (72, false, 8), (75, true, 14), (81, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1476, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1416, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1476, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1416, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse7)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 1), (14, true, 1), (15, true, 2), (16, true, 2), (19, true, 2), (21, true, 1), (24, true, 1), (25, true, 1), (27, true, 8), (29, true, 2), (31, true, 1), (33, true, 1), (34, true, 2), (35, true, 1), (38, true, 1), (40, true, 1), (41, true, 2), (42, true, 2), (44, true, 2), (46, true, 1), (47, true, 2), (48, true, 8), (49, true, 1), (50, true, 2), (51, true, 2), (53, true, 2), (54, true, 2), (56, true, 4), (58, true, 1), (59, true, 1), (60, true, 2), (62, true, 1), (63, true, 10), (64, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 4), (72, false, 8), (75, true, 14), (82, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse7_subset r hr


end ProofLab.Erdos1011N41
