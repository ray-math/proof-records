import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse313

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf626 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1332, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1332, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse313)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (8, true, 48), (10, true, 48), (11, true, 126), (12, true, 84), (13, true, 42), (14, true, 126), (16, true, 12), (17, true, 36), (18, true, 30), (20, true, 18), (22, true, 48), (23, true, 48), (26, true, 126), (28, true, 30), (29, true, 18), (30, true, 126), (31, true, 56), (32, true, 70), (33, true, 126), (34, true, 48), (37, true, 48), (39, true, 12), (40, true, 36), (41, true, 48), (42, true, 14), (43, true, 112), (44, true, 56), (45, true, 70), (46, true, 126), (48, true, 48), (50, true, 24), (51, true, 24), (53, true, 48), (54, true, 48), (55, true, 140), (56, true, 14), (57, true, 98), (58, true, 30), (60, true, 18), (61, true, 84), (62, true, 140), (63, true, 28), (64, true, 14), (65, true, 140), (66, true, 252), (67, true, 126), (68, true, 48), (71, true, 48), (72, true, 48), (74, true, 48), (75, true, 18), (76, true, 30), (79, true, 48), (80, true, 15), (81, true, 126), (82, true, 126), (83, true, 126), (84, true, 126), (85, true, 126), (86, true, 126), (87, true, 126), (88, true, 126), (89, true, 126), (92, false, 630), (94, false, 126), (95, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse313_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf627 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse313)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (7, true, 126), (9, true, 36), (10, true, 162), (11, true, 198), (12, true, 132), (13, true, 66), (14, true, 198), (15, true, 54), (16, true, 108), (18, true, 36), (19, true, 90), (20, true, 36), (21, true, 18), (22, true, 144), (24, true, 162), (25, true, 1422), (27, true, 162), (30, true, 198), (31, true, 88), (32, true, 110), (33, true, 198), (35, true, 162), (36, true, 162), (38, true, 162), (41, true, 162), (42, true, 22), (43, true, 176), (44, true, 88), (45, true, 110), (46, true, 198), (47, true, 162), (49, true, 162), (52, true, 162), (54, true, 162), (55, true, 220), (56, true, 22), (57, true, 154), (59, true, 162), (61, true, 132), (62, true, 220), (63, true, 44), (64, true, 22), (65, true, 220), (66, true, 396), (67, true, 198), (69, true, 162), (70, true, 36), (71, true, 126), (73, true, 162), (74, true, 162), (75, true, 54), (76, true, 72), (77, true, 36), (78, true, 63), (79, true, 36), (81, true, 198), (82, true, 198), (83, true, 198), (84, true, 198), (86, true, 198), (87, true, 198), (88, true, 198), (89, true, 198), (92, false, 990), (95, false, 1422)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse313_subset r hr


end ProofLab.Erdos1011N41
