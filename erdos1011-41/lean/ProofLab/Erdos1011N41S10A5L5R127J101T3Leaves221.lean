import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse221

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf442 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse221)
    (cert := [(0, true, 198), (1, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (8, true, 18), (9, true, 36), (10, true, 108), (11, true, 54), (13, true, 108), (14, true, 198), (15, true, 132), (16, true, 66), (18, true, 198), (19, true, 126), (20, true, 36), (24, true, 162), (25, true, 162), (27, true, 72), (29, true, 90), (30, true, 198), (31, true, 1422), (34, true, 162), (37, true, 198), (38, true, 88), (39, true, 110), (41, true, 198), (42, true, 162), (45, true, 162), (47, true, 162), (48, true, 162), (50, true, 22), (51, true, 176), (52, true, 88), (53, true, 110), (54, true, 198), (55, true, 162), (57, true, 162), (59, true, 162), (60, true, 162), (62, true, 220), (63, true, 22), (65, true, 154), (69, true, 162), (71, true, 132), (74, true, 220), (75, true, 44), (76, true, 22), (77, true, 220), (78, true, 396), (79, true, 198), (80, true, 18), (81, true, 144), (83, true, 162), (85, true, 162), (89, true, 162), (91, true, 90), (92, true, 36), (93, true, 36), (94, true, 63), (95, true, 36), (97, true, 198), (98, true, 198), (100, true, 198), (101, true, 198), (102, true, 198), (104, true, 198), (105, true, 198), (108, false, 594), (110, true, 198), (111, false, 1422)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse221_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf443 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse221)
    (cert := [(0, true, 198), (2, true, 198), (3, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (8, true, 54), (9, true, 90), (11, true, 18), (12, true, 126), (14, true, 198), (15, true, 198), (17, true, 198), (21, true, 108), (22, true, 36), (23, true, 144), (26, true, 144), (27, true, 126), (28, true, 18), (30, true, 198), (32, true, 198), (33, true, 1242), (35, true, 144), (36, true, 198), (40, true, 198), (41, true, 198), (43, true, 144), (44, true, 144), (46, true, 144), (49, true, 144), (51, true, 198), (53, true, 198), (54, true, 198), (56, true, 144), (58, true, 144), (59, true, 144), (61, true, 144), (62, true, 22), (63, true, 22), (64, true, 220), (65, true, 110), (66, true, 22), (67, true, 72), (68, true, 72), (70, true, 22), (71, true, 220), (72, true, 22), (73, true, 110), (74, true, 22), (76, true, 22), (77, true, 220), (78, true, 396), (79, true, 198), (82, true, 144), (84, true, 144), (86, true, 36), (87, true, 54), (88, true, 54), (90, true, 144), (92, true, 144), (94, true, 45), (95, true, 54), (96, true, 198), (99, true, 198), (100, true, 198), (101, true, 198), (102, true, 198), (104, true, 198), (106, true, 198), (108, false, 594), (110, true, 198), (111, true, 198), (112, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse221_subset r hr


end ProofLab.Erdos1011N41
