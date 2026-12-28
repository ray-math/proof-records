import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse270

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf540 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse270)
    (cert := [(1, true, 198), (2, true, 198), (3, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (8, true, 162), (10, true, 54), (11, true, 108), (13, true, 198), (14, true, 198), (16, true, 198), (17, true, 144), (18, true, 18), (20, true, 36), (21, true, 126), (22, true, 162), (26, true, 162), (27, true, 1422), (30, true, 162), (32, true, 198), (34, true, 198), (35, true, 198), (36, true, 162), (38, true, 162), (40, true, 162), (43, true, 36), (44, true, 126), (45, true, 66), (47, true, 132), (48, true, 110), (50, true, 88), (51, true, 198), (52, true, 162), (54, true, 162), (56, true, 162), (58, true, 72), (59, true, 90), (60, true, 220), (61, true, 154), (62, true, 22), (64, true, 162), (66, true, 22), (67, true, 110), (68, true, 22), (69, true, 22), (70, true, 220), (72, true, 22), (73, true, 220), (74, true, 396), (75, true, 198), (77, true, 162), (79, true, 162), (81, true, 162), (82, true, 18), (83, true, 108), (84, true, 36), (85, true, 90), (87, true, 72), (88, true, 63), (89, true, 36), (90, true, 198), (93, true, 198), (94, true, 198), (95, true, 198), (96, true, 198), (97, true, 198), (99, true, 198), (100, true, 198), (102, false, 792), (104, false, 1422)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse270_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf541 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse270)
    (cert := [(0, true, 198), (2, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (9, true, 144), (10, true, 54), (11, true, 90), (12, true, 198), (14, true, 132), (15, true, 66), (16, true, 198), (18, true, 90), (19, true, 54), (21, true, 144), (22, true, 54), (23, true, 72), (24, true, 18), (25, true, 108), (26, true, 36), (28, true, 198), (29, true, 1242), (31, true, 144), (32, true, 198), (33, true, 88), (34, true, 110), (35, true, 198), (37, true, 144), (39, true, 144), (41, true, 144), (42, true, 144), (46, true, 22), (47, true, 176), (48, true, 88), (49, true, 110), (51, true, 198), (53, true, 144), (55, true, 144), (57, true, 144), (59, true, 144), (60, true, 220), (61, true, 22), (63, true, 154), (65, true, 144), (67, true, 132), (70, true, 220), (71, true, 44), (72, true, 22), (73, true, 220), (74, true, 396), (75, true, 198), (76, true, 144), (78, true, 144), (80, true, 144), (83, true, 144), (85, true, 36), (86, true, 54), (87, true, 54), (88, true, 45), (89, true, 54), (91, true, 198), (92, true, 198), (94, true, 198), (95, true, 198), (96, true, 198), (97, true, 198), (99, true, 198), (100, true, 198), (102, false, 792), (104, true, 198), (105, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse270_subset r hr


end ProofLab.Erdos1011N41
