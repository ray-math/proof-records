import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse309

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf618 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse309)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 126), (8, true, 108), (9, true, 18), (10, true, 198), (11, true, 198), (12, true, 198), (13, true, 72), (14, true, 54), (15, true, 90), (16, true, 36), (17, true, 126), (18, true, 126), (19, true, 1062), (21, true, 198), (22, true, 126), (24, true, 198), (25, true, 66), (26, true, 132), (27, true, 198), (29, true, 126), (31, true, 126), (32, true, 126), (34, true, 126), (35, true, 88), (36, true, 110), (37, true, 88), (38, true, 110), (39, true, 198), (40, true, 126), (43, true, 126), (44, true, 126), (46, true, 18), (47, true, 108), (48, true, 22), (49, true, 132), (50, true, 220), (51, true, 22), (52, true, 126), (54, true, 154), (55, true, 22), (56, true, 220), (57, true, 22), (58, true, 220), (59, true, 396), (60, true, 198), (62, true, 126), (63, true, 126), (65, true, 126), (66, true, 72), (67, true, 54), (68, true, 36), (69, true, 90), (70, true, 27), (71, true, 72), (73, true, 198), (74, true, 198), (75, true, 198), (76, true, 198), (77, true, 198), (78, true, 198), (79, true, 198), (80, false, 792), (81, true, 198), (83, true, 198), (84, false, 1062)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse309_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf619 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse309)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (7, true, 6), (9, true, 6), (10, true, 18), (11, true, 18), (12, true, 18), (14, true, 6), (15, true, 6), (17, true, 6), (18, true, 6), (20, true, 18), (21, true, 18), (23, true, 6), (24, true, 18), (25, true, 6), (26, true, 12), (27, true, 18), (28, true, 6), (30, true, 6), (33, true, 6), (34, true, 6), (35, true, 8), (36, true, 10), (37, true, 8), (38, true, 10), (39, true, 18), (41, true, 6), (42, true, 6), (45, true, 6), (47, true, 6), (48, true, 2), (49, true, 12), (50, true, 20), (51, true, 2), (53, true, 6), (54, true, 14), (55, true, 2), (56, true, 20), (57, true, 2), (58, true, 20), (59, true, 36), (60, true, 18), (61, true, 6), (63, true, 6), (64, true, 6), (66, true, 6), (68, true, 6), (71, true, 6), (72, true, 3), (73, true, 18), (74, true, 18), (75, true, 18), (76, true, 18), (77, true, 18), (78, true, 18), (79, true, 18), (80, false, 72), (81, true, 18), (83, true, 18), (84, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse309_subset r hr


end ProofLab.Erdos1011N41
