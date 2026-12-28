import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse344

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf688 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse344)
    (cert := [(2, true, 12), (7, true, 30), (12, true, 10), (13, true, 20), (15, true, 12), (16, true, 18), (17, true, 12), (18, true, 12), (19, true, 6), (28, true, 10), (29, true, 20), (30, true, 12), (31, true, 12), (32, true, 6), (33, true, 12), (34, true, 18), (41, true, 30), (44, true, 30), (46, true, 30), (55, true, 60), (60, true, 60), (61, true, 12), (63, true, 42), (64, true, 4), (66, true, 64), (67, true, 8), (69, true, 38), (78, true, 15), (84, true, 8), (90, false, 330)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse344_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf689 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse344)
    (cert := [(0, true, 198), (1, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (8, true, 108), (9, true, 54), (10, true, 36), (11, true, 126), (13, true, 198), (14, true, 132), (16, true, 66), (18, true, 198), (20, true, 162), (21, true, 162), (22, true, 90), (23, true, 72), (24, true, 18), (25, true, 144), (26, true, 1620), (27, true, 162), (29, true, 198), (30, true, 88), (31, true, 110), (33, true, 198), (35, true, 162), (36, true, 90), (37, true, 72), (38, true, 162), (39, true, 162), (40, true, 22), (41, true, 176), (42, true, 88), (43, true, 110), (45, true, 198), (47, true, 162), (48, true, 36), (49, true, 126), (50, true, 162), (51, true, 162), (52, true, 220), (53, true, 22), (54, true, 154), (56, true, 144), (57, true, 18), (58, true, 132), (59, true, 220), (60, true, 44), (61, true, 22), (62, true, 220), (65, true, 396), (68, true, 198), (70, true, 162), (71, true, 162), (72, true, 54), (73, true, 108), (74, true, 162), (75, true, 162), (76, true, 63), (77, true, 36), (79, true, 198), (80, true, 198), (81, true, 198), (82, true, 198), (83, true, 198), (84, true, 198), (85, true, 198), (86, true, 198), (88, true, 198), (91, false, 1188), (92, false, 1620)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse344_subset r hr


end ProofLab.Erdos1011N41
