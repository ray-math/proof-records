import ProofLab.Erdos1011N41S10A6L5StarR253J101T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(1460, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(1460, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse5)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (9, true, 10), (11, true, 2), (13, true, 5), (14, true, 5), (16, true, 2), (17, true, 2), (18, true, 10), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 4), (24, true, 8), (26, true, 5), (27, true, 5), (29, true, 5), (30, true, 72), (31, true, 2), (32, true, 2), (33, true, 2), (35, true, 2), (36, true, 2), (37, true, 12), (38, true, 5), (39, true, 2), (40, true, 5), (42, true, 10), (46, true, 5), (47, true, 5), (48, true, 5), (49, true, 10), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 12), (54, true, 10), (55, true, 5), (56, true, 5), (57, true, 10), (58, true, 72), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 12), (64, true, 2), (65, true, 12), (66, true, 6), (67, true, 6), (68, true, 8), (69, true, 4), (70, true, 22), (71, true, 5), (73, true, 10), (74, true, 5), (75, true, 2), (76, true, 3), (77, true, 80), (78, true, 10), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (84, true, 10), (86, false, 72), (89, true, 102), (91, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse5)
    (cert := [(0, true, 10), (1, true, 8), (2, true, 2), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (10, true, 2), (12, true, 5), (14, true, 5), (15, true, 10), (16, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (22, true, 2), (23, true, 4), (25, true, 8), (26, true, 5), (28, true, 5), (29, true, 5), (30, true, 72), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (36, true, 2), (37, true, 12), (38, true, 5), (39, true, 2), (41, true, 5), (43, true, 5), (44, true, 5), (45, true, 5), (47, true, 5), (48, true, 5), (49, true, 10), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 12), (54, true, 10), (55, true, 5), (58, true, 82), (59, true, 5), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 12), (64, true, 2), (65, true, 12), (66, true, 4), (67, true, 8), (68, true, 8), (69, true, 4), (70, true, 22), (71, true, 5), (72, true, 5), (73, true, 10), (75, true, 2), (76, true, 3), (77, true, 82), (78, true, 10), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 8), (83, true, 10), (86, false, 72), (89, true, 102), (92, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse5_subset r hr


end ProofLab.Erdos1011N41
