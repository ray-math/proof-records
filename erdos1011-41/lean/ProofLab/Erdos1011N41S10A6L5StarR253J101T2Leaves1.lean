import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse1)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (7, true, 3), (8, true, 3), (9, true, 6), (12, true, 3), (13, true, 3), (15, true, 3), (16, true, 3), (18, true, 6), (20, true, 6), (22, true, 24), (23, true, 6), (26, true, 36), (27, true, 33), (30, true, 6), (31, true, 5), (32, true, 1), (35, true, 6), (37, true, 1), (38, true, 4), (39, true, 7), (41, true, 6), (42, true, 12), (44, true, 6), (46, true, 6), (47, true, 3), (48, true, 3), (49, true, 3), (50, true, 3), (52, true, 6), (55, true, 12), (56, true, 1), (57, true, 5), (58, true, 2), (59, true, 3), (60, true, 7), (62, true, 4), (64, true, 7), (65, true, 1), (67, true, 2), (68, true, 3), (69, true, 3), (70, true, 3), (71, true, 3), (72, true, 3), (73, true, 36), (74, true, 3), (75, true, 3), (77, false, 24), (80, true, 36), (81, false, 33)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse1)
    (cert := [(0, true, 9), (1, true, 9), (2, true, 9), (3, true, 9), (4, true, 9), (5, true, 9), (6, true, 9), (8, true, 9), (10, true, 8), (11, true, 10), (12, true, 9), (13, true, 9), (14, true, 18), (17, true, 10), (18, true, 8), (19, true, 10), (21, true, 8), (22, true, 72), (23, true, 18), (24, true, 9), (25, true, 90), (28, true, 9), (29, true, 18), (32, true, 10), (33, true, 8), (34, true, 99), (36, true, 18), (39, true, 2), (40, true, 34), (41, true, 18), (42, true, 36), (43, true, 18), (45, true, 18), (47, true, 18), (49, true, 9), (50, true, 9), (51, true, 9), (53, true, 9), (54, true, 36), (57, true, 18), (60, true, 2), (61, true, 34), (62, true, 1), (63, true, 2), (64, true, 10), (66, true, 2), (67, true, 5), (68, true, 9), (69, true, 9), (70, true, 9), (71, true, 9), (72, true, 9), (73, true, 9), (74, true, 9), (75, true, 9), (77, false, 72), (79, true, 9), (80, true, 90), (81, true, 9), (85, false, 99)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
