import ProofLab.Erdos1011N41S10A7L5EdgeR253J101T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J101t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse5)
    (cert := [(0, true, 16), (1, true, 12), (2, true, 8), (3, true, 16), (5, true, 4), (9, true, 11), (10, true, 5), (11, true, 5), (12, true, 16), (13, true, 16), (14, true, 11), (15, true, 8), (16, true, 16), (17, true, 16), (18, true, 16), (19, true, 144), (20, true, 16), (21, true, 16), (22, true, 16), (24, true, 10), (25, true, 10), (26, true, 6), (27, true, 6), (29, true, 16), (30, true, 8), (31, true, 6), (32, true, 4), (34, true, 2), (35, true, 6), (36, true, 128), (38, true, 24), (40, true, 6), (43, true, 6), (44, true, 16), (45, true, 14), (46, true, 6), (47, true, 4), (48, true, 10), (49, true, 16), (51, true, 24), (53, true, 24), (55, true, 24), (56, true, 16), (57, true, 8), (58, true, 8), (59, true, 16), (61, true, 48), (63, true, 6), (64, true, 4), (65, true, 10), (66, true, 16), (70, true, 6), (71, true, 6), (72, true, 6), (73, true, 144), (74, true, 8), (75, true, 16), (76, true, 16), (77, true, 12), (80, false, 128)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J101t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse5)
    (cert := [(3, true, 2), (4, true, 4), (6, true, 4), (7, true, 4), (8, true, 2), (9, true, 3), (10, true, 1), (11, true, 1), (12, true, 4), (13, true, 4), (14, true, 3), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 2), (25, true, 22), (26, true, 2), (28, true, 2), (29, true, 4), (31, true, 2), (33, true, 2), (35, true, 2), (37, true, 24), (39, true, 4), (40, true, 2), (41, true, 20), (42, true, 2), (44, true, 2), (45, true, 4), (46, true, 2), (47, true, 2), (49, true, 4), (50, true, 4), (52, true, 4), (54, true, 4), (56, true, 4), (58, true, 4), (60, true, 8), (62, true, 2), (67, true, 4), (68, true, 2), (69, true, 2), (71, true, 2), (73, true, 4), (74, true, 4), (75, true, 4), (77, true, 4), (80, true, 24), (81, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse5_subset r hr


end ProofLab.Erdos1011N41
