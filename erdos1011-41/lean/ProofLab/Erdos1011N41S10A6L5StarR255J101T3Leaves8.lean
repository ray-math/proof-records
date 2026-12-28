import ProofLab.Erdos1011N41S10A6L5StarR255J101T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse8)
    (cert := [(0, true, 266), (3, true, 266), (4, true, 266), (6, true, 266), (7, true, 266), (8, true, 266), (9, true, 196), (10, true, 196), (11, true, 70), (12, true, 266), (13, true, 266), (14, true, 70), (15, true, 152), (16, true, 114), (17, true, 266), (18, true, 42), (19, true, 42), (20, true, 42), (22, true, 76), (23, true, 42), (33, true, 266), (34, true, 42), (35, true, 266), (36, true, 42), (37, true, 42), (38, true, 266), (39, true, 224), (40, true, 224), (41, true, 266), (44, true, 76), (45, true, 42), (46, true, 224), (48, true, 84), (49, true, 126), (50, true, 182), (52, true, 84), (54, true, 140), (56, true, 168), (58, true, 84), (59, true, 76), (61, true, 76), (65, true, 76), (66, true, 76), (67, true, 190), (68, true, 114), (70, true, 38), (72, true, 70), (73, true, 224), (74, true, 14), (77, true, 84), (79, true, 14), (80, true, 70), (82, true, 42), (83, true, 84), (86, true, 42), (88, true, 42), (89, true, 38), (90, true, 53), (91, true, 266), (92, true, 266), (94, true, 266), (96, true, 266), (97, true, 266), (99, true, 714), (100, true, 266)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse8)
    (cert := [(0, true, 182), (1, true, 56), (2, true, 182), (3, true, 126), (4, true, 126), (5, true, 56), (6, true, 182), (7, true, 182), (9, true, 182), (12, true, 182), (13, true, 182), (18, true, 42), (19, true, 42), (20, true, 42), (21, true, 104), (23, true, 42), (24, true, 182), (25, true, 182), (26, true, 182), (27, true, 70), (28, true, 182), (29, true, 182), (30, true, 182), (31, true, 182), (32, true, 140), (34, true, 42), (36, true, 42), (37, true, 42), (42, true, 78), (43, true, 26), (45, true, 42), (46, true, 140), (47, true, 84), (49, true, 140), (50, true, 84), (51, true, 28), (53, true, 56), (54, true, 70), (55, true, 140), (56, true, 14), (57, true, 84), (60, true, 104), (62, true, 78), (63, true, 26), (64, true, 104), (66, true, 104), (67, true, 78), (69, true, 156), (71, true, 52), (73, true, 140), (74, true, 84), (75, true, 56), (76, true, 28), (78, true, 84), (81, true, 42), (84, true, 84), (85, true, 42), (87, true, 6), (88, true, 36), (89, true, 49), (91, true, 182), (93, true, 182), (94, true, 182), (95, true, 1484)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
