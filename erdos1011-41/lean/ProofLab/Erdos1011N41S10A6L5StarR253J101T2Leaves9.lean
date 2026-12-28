import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse9)
    (cert := [(0, true, 3), (1, true, 3), (3, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (9, true, 3), (10, true, 5), (11, true, 1), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 6), (18, true, 2), (19, true, 1), (20, true, 3), (21, true, 27), (22, true, 6), (23, true, 3), (25, true, 33), (27, true, 3), (28, true, 36), (30, true, 6), (33, true, 6), (35, true, 6), (38, true, 7), (39, true, 4), (40, true, 1), (41, true, 6), (42, true, 12), (45, true, 6), (46, true, 6), (48, true, 3), (49, true, 3), (50, true, 3), (51, true, 3), (52, true, 6), (54, true, 12), (56, true, 6), (58, true, 5), (60, true, 7), (61, true, 4), (62, true, 2), (63, true, 7), (66, true, 1), (68, true, 6), (69, true, 3), (70, true, 3), (71, true, 3), (72, true, 36), (73, true, 3), (74, true, 3), (76, false, 27), (77, true, 39), (78, true, 3), (79, false, 33)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse9_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse9)
    (cert := [(0, true, 36), (1, true, 36), (2, true, 18), (3, true, 36), (4, true, 18), (5, true, 36), (7, true, 18), (8, true, 36), (9, true, 36), (10, true, 54), (12, true, 18), (13, true, 36), (14, true, 18), (15, true, 36), (17, true, 54), (19, true, 54), (21, true, 198), (22, true, 54), (23, true, 36), (24, true, 36), (26, true, 36), (27, true, 18), (29, true, 324), (31, true, 54), (32, true, 46), (33, true, 8), (34, true, 54), (36, true, 8), (37, true, 32), (39, true, 52), (40, true, 16), (41, true, 54), (42, true, 108), (43, true, 36), (44, true, 18), (47, true, 54), (49, true, 54), (50, true, 18), (51, true, 36), (53, true, 54), (55, true, 108), (56, true, 8), (57, true, 46), (58, true, 16), (59, true, 30), (60, true, 62), (61, true, 26), (63, true, 62), (64, true, 8), (65, true, 10), (67, true, 36), (68, true, 18), (69, true, 27), (70, true, 36), (71, true, 36), (72, true, 36), (73, true, 36), (74, true, 36), (76, false, 198), (77, true, 18), (78, true, 72), (79, true, 36), (80, false, 324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse9_subset r hr


end ProofLab.Erdos1011N41
