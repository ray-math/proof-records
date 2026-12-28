import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse0)
    (cert := [(0, true, 36), (1, true, 36), (2, true, 36), (3, true, 36), (4, true, 36), (5, true, 54), (6, true, 36), (8, true, 36), (9, true, 36), (10, true, 58), (12, true, 14), (13, true, 36), (14, true, 36), (15, true, 18), (16, true, 36), (17, true, 36), (18, true, 72), (20, true, 28), (21, true, 34), (22, true, 10), (23, true, 288), (24, true, 72), (25, true, 594), (29, true, 90), (30, true, 14), (31, true, 52), (32, true, 6), (33, true, 72), (35, true, 86), (37, true, 76), (39, true, 72), (40, true, 162), (42, true, 90), (43, true, 18), (44, true, 36), (45, true, 36), (47, true, 90), (48, true, 36), (49, true, 36), (50, true, 18), (52, true, 90), (55, true, 180), (56, true, 72), (58, true, 76), (59, true, 86), (60, true, 50), (62, true, 86), (63, true, 14), (64, true, 4), (65, true, 36), (66, true, 18), (67, true, 27), (68, true, 18), (69, true, 36), (70, true, 36), (71, true, 36), (72, true, 36), (73, true, 36), (75, false, 288), (77, false, 594)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (10, true, 5), (11, true, 1), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (19, true, 6), (20, true, 2), (21, true, 1), (22, true, 3), (23, true, 24), (24, true, 6), (26, true, 36), (27, true, 33), (28, true, 6), (31, true, 6), (34, true, 6), (36, true, 7), (37, true, 4), (38, true, 1), (39, true, 6), (40, true, 12), (41, true, 6), (44, true, 6), (46, true, 6), (48, true, 3), (49, true, 3), (51, true, 3), (53, true, 3), (54, true, 12), (56, true, 6), (57, true, 5), (58, true, 7), (60, true, 4), (61, true, 2), (62, true, 7), (63, true, 1), (65, true, 3), (66, true, 3), (67, true, 3), (69, true, 36), (70, true, 3), (71, true, 3), (72, true, 3), (73, true, 3), (75, false, 24), (77, true, 36), (78, false, 33)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse0_subset r hr


end ProofLab.Erdos1011N41
