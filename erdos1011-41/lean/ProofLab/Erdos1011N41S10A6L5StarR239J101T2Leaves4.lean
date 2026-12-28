import ProofLab.Erdos1011N41S10A6L5StarR239J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4)
    (cert := [(0, true, 16), (1, true, 16), (3, true, 16), (8, true, 16), (9, true, 16), (10, true, 168), (11, true, 16), (12, true, 16), (13, true, 16), (14, true, 8), (15, true, 16), (17, true, 9), (18, true, 16), (20, true, 16), (22, true, 8), (23, true, 14), (24, true, 14), (26, true, 16), (27, true, 8), (28, true, 16), (31, true, 24), (32, true, 152), (35, true, 14), (37, true, 14), (39, true, 8), (40, true, 16), (41, true, 24), (43, true, 16), (44, true, 8), (45, true, 16), (46, true, 8), (50, true, 48), (51, true, 14), (53, true, 2), (54, true, 12), (56, true, 2), (57, true, 2), (58, true, 10), (60, true, 14), (61, true, 14), (63, true, 14), (65, true, 38), (67, true, 7), (69, true, 7), (70, true, 38), (72, true, 16), (73, true, 8), (75, true, 48), (81, true, 24), (82, true, 7), (83, true, 5), (84, true, 16), (85, true, 16), (87, true, 16), (88, true, 16), (90, true, 24), (91, true, 16), (92, false, 152)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4)
    (cert := [(0, true, 9), (2, true, 18), (4, true, 9), (5, true, 9), (6, true, 9), (7, true, 18), (9, true, 18), (10, true, 18), (11, true, 9), (12, true, 18), (13, true, 18), (16, true, 18), (18, true, 18), (19, true, 18), (21, true, 18), (23, true, 18), (25, true, 18), (26, true, 18), (28, true, 18), (29, true, 16), (30, true, 2), (33, true, 18), (34, true, 216), (36, true, 18), (38, true, 18), (41, true, 10), (42, true, 8), (44, true, 18), (45, true, 18), (47, true, 4), (48, true, 2), (49, true, 20), (50, true, 10), (52, true, 18), (55, true, 18), (57, true, 18), (59, true, 18), (62, true, 18), (64, true, 18), (66, true, 36), (68, true, 18), (71, true, 36), (72, true, 18), (74, true, 2), (76, true, 2), (77, true, 12), (78, true, 20), (79, true, 2), (80, true, 20), (82, true, 9), (85, true, 18), (86, true, 18), (87, true, 18), (88, true, 9), (91, true, 18), (92, true, 18), (93, false, 216)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_subset r hr


end ProofLab.Erdos1011N41
