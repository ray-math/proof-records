import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse20)
    (cert := [(0, true, 28), (1, true, 19), (3, true, 9), (5, true, 317), (6, true, 4), (7, true, 28), (8, true, 28), (9, true, 28), (10, true, 24), (11, true, 4), (12, true, 42), (13, true, 28), (14, true, 28), (15, true, 14), (16, true, 9), (17, true, 28), (18, true, 15), (19, true, 22), (22, true, 70), (23, true, 28), (24, true, 28), (25, true, 14), (27, true, 70), (28, true, 70), (30, true, 70), (32, true, 140), (34, true, 9), (35, true, 28), (36, true, 322), (37, true, 1269), (38, true, 37), (39, true, 9), (40, true, 28), (41, true, 326), (42, true, 70), (43, true, 28), (44, true, 28), (45, true, 746), (46, true, 70), (47, true, 70), (48, true, 70), (49, true, 70), (50, true, 140), (51, true, 9), (52, true, 28), (53, true, 70), (55, true, 37), (56, true, 10), (58, true, 97), (59, true, 6), (61, true, 31), (64, true, 107), (65, true, 392), (69, true, 70), (70, true, 70), (71, true, 70), (72, true, 140), (73, true, 70), (74, true, 28), (75, true, 14), (76, true, 28), (77, true, 70), (78, true, 140), (79, true, 70), (81, true, 140), (82, true, 140), (85, true, 140), (87, true, 37), (90, true, 107), (91, true, 4), (92, true, 4), (93, true, 2), (94, true, 33), (98, true, 19), (99, true, 28), (100, true, 28), (101, true, 10), (102, true, 28), (103, false, 322), (112, false, 1269), (114, false, 326), (115, true, 802), (116, false, 392)])
    (bcert := [(67, true, 15)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse20_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse20)
    (cert := [(0, true, 4), (2, true, 6), (3, true, 10), (4, true, 6), (5, true, 4), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (13, true, 4), (17, true, 5), (18, true, 5), (20, true, 2), (21, true, 2), (23, true, 4), (26, true, 4), (28, true, 4), (29, true, 4), (31, true, 4), (33, true, 10), (35, true, 5), (36, true, 16), (37, true, 74), (38, true, 5), (40, true, 5), (41, true, 4), (42, true, 4), (43, true, 10), (44, true, 10), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 14), (51, true, 5), (53, true, 4), (54, true, 5), (56, true, 10), (57, true, 5), (60, true, 5), (62, true, 5), (63, true, 10), (66, true, 10), (67, true, 14), (68, true, 10), (69, true, 4), (70, true, 4), (71, true, 4), (72, true, 14), (73, true, 4), (76, true, 4), (77, true, 4), (78, true, 14), (80, true, 4), (81, true, 14), (82, true, 2), (83, true, 10), (84, true, 2), (85, true, 14), (86, true, 5), (88, true, 5), (89, true, 10), (95, true, 4), (96, true, 1), (97, true, 10), (99, true, 10), (100, true, 10), (101, true, 10), (102, true, 10), (103, false, 16), (112, false, 74), (114, false, 4), (115, true, 20), (116, true, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse20_subset r hr


end ProofLab.Erdos1011N41
