import ProofLab.Erdos1011N41S10A7L5EdgeR253J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse4)
    (cert := [(0, true, 10), (1, true, 16), (4, true, 16), (6, true, 8), (7, true, 6), (9, true, 11), (10, true, 5), (11, true, 5), (12, true, 16), (13, true, 16), (14, true, 11), (15, true, 8), (16, true, 16), (17, true, 16), (18, true, 16), (19, true, 144), (20, true, 16), (21, true, 16), (22, true, 16), (23, true, 10), (24, true, 6), (25, true, 6), (27, true, 6), (28, true, 8), (29, true, 16), (31, true, 6), (34, true, 6), (35, true, 6), (39, true, 128), (42, true, 24), (44, true, 6), (45, true, 6), (48, true, 4), (50, true, 10), (51, true, 16), (52, true, 6), (54, true, 10), (55, true, 4), (56, true, 16), (57, true, 24), (58, true, 24), (59, true, 8), (60, true, 16), (61, true, 16), (62, true, 8), (63, true, 24), (66, true, 48), (67, true, 6), (68, true, 4), (69, true, 16), (70, true, 10), (74, true, 6), (76, true, 6), (78, true, 6), (79, true, 16), (80, true, 16), (81, true, 144), (82, true, 8), (83, true, 16), (87, false, 128)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse4)
    (cert := [(2, true, 18), (3, true, 18), (5, true, 9), (6, true, 18), (8, true, 9), (9, true, 117), (12, true, 9), (13, true, 18), (15, true, 18), (16, true, 18), (17, true, 18), (18, true, 18), (19, true, 18), (20, true, 18), (21, true, 18), (22, true, 18), (25, true, 27), (26, true, 9), (27, true, 18), (30, true, 17), (31, true, 5), (32, true, 5), (33, true, 27), (36, true, 27), (37, true, 99), (38, true, 18), (40, true, 117), (41, true, 9), (43, true, 15), (44, true, 12), (45, true, 26), (46, true, 1), (47, true, 5), (49, true, 20), (50, true, 6), (51, true, 32), (53, true, 27), (56, true, 63), (64, true, 18), (65, true, 18), (67, true, 27), (69, true, 32), (70, true, 31), (71, true, 14), (72, true, 32), (73, true, 18), (75, true, 9), (77, true, 9), (79, true, 18), (80, true, 18), (81, true, 9), (84, true, 9), (85, false, 99), (86, true, 18), (87, true, 117)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse4_subset r hr


end ProofLab.Erdos1011N41
