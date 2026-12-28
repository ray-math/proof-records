import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse312

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf624 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse312)
    (cert := [(6, true, 30), (12, true, 30), (14, true, 30), (16, true, 30), (25, true, 20), (26, true, 10), (27, true, 4), (28, true, 2), (29, true, 24), (30, true, 20), (31, true, 10), (36, true, 20), (37, true, 10), (39, true, 4), (40, true, 2), (41, true, 24), (42, true, 20), (43, true, 10), (50, true, 60), (52, true, 4), (54, true, 64), (59, true, 30), (61, true, 60), (62, true, 20), (64, true, 50), (76, true, 15), (83, true, 20), (86, false, 330)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse312_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf625 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1332, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1332, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse312)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (7, true, 198), (8, true, 108), (9, true, 36), (10, true, 144), (11, true, 198), (13, true, 132), (14, true, 66), (15, true, 198), (17, true, 90), (18, true, 54), (19, true, 54), (20, true, 90), (21, true, 144), (22, true, 144), (23, true, 1242), (24, true, 144), (26, true, 198), (27, true, 88), (28, true, 110), (31, true, 198), (32, true, 144), (33, true, 144), (34, true, 144), (35, true, 144), (37, true, 22), (38, true, 176), (39, true, 88), (40, true, 110), (42, true, 198), (44, true, 144), (45, true, 144), (46, true, 144), (47, true, 144), (48, true, 220), (49, true, 22), (50, true, 154), (51, true, 144), (53, true, 132), (55, true, 220), (56, true, 44), (57, true, 22), (58, true, 220), (60, true, 396), (63, true, 198), (65, true, 144), (66, true, 18), (67, true, 126), (68, true, 144), (69, true, 108), (70, true, 36), (71, true, 18), (72, true, 72), (73, true, 54), (74, true, 45), (75, true, 54), (77, true, 198), (78, true, 198), (79, true, 198), (80, true, 198), (81, true, 198), (82, true, 198), (83, true, 198), (84, true, 198), (85, true, 198), (88, false, 990), (90, false, 198), (91, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse312_subset r hr


end ProofLab.Erdos1011N41
