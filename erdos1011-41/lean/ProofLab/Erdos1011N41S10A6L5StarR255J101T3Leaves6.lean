import ProofLab.Erdos1011N41S10A6L5StarR255J101T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse6)
    (cert := [(1, true, 24), (2, true, 102), (4, true, 78), (5, true, 78), (6, true, 24), (7, true, 78), (8, true, 66), (9, true, 102), (10, true, 24), (11, true, 36), (12, true, 54), (13, true, 102), (14, true, 102), (15, true, 48), (18, true, 102), (19, true, 18), (20, true, 18), (21, true, 18), (24, true, 34), (25, true, 18), (26, true, 68), (27, true, 18), (28, true, 102), (29, true, 18), (30, true, 102), (32, true, 102), (33, true, 34), (35, true, 18), (38, true, 102), (39, true, 102), (40, true, 84), (41, true, 36), (42, true, 84), (43, true, 84), (44, true, 36), (47, true, 36), (48, true, 84), (49, true, 36), (50, true, 36), (51, true, 34), (54, true, 34), (55, true, 34), (58, true, 34), (59, true, 34), (60, true, 102), (62, true, 54), (63, true, 66), (64, true, 36), (67, true, 6), (68, true, 30), (69, true, 12), (71, true, 6), (72, true, 36), (75, true, 18), (76, true, 18), (77, true, 17), (78, true, 16), (79, true, 102), (80, true, 102), (82, true, 102), (83, true, 102), (85, true, 68), (86, true, 102), (87, true, 84), (92, true, 102), (93, true, 288)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse6)
    (cert := [(0, true, 266), (1, true, 266), (2, true, 266), (3, true, 266), (4, true, 266), (8, true, 140), (11, true, 126), (12, true, 266), (13, true, 266), (14, true, 266), (16, true, 152), (17, true, 114), (18, true, 266), (19, true, 42), (20, true, 42), (21, true, 42), (22, true, 38), (23, true, 38), (25, true, 42), (26, true, 266), (27, true, 42), (28, true, 266), (29, true, 42), (30, true, 266), (31, true, 266), (34, true, 76), (35, true, 42), (36, true, 266), (37, true, 224), (41, true, 84), (42, true, 224), (43, true, 84), (44, true, 224), (45, true, 70), (46, true, 14), (48, true, 224), (49, true, 84), (50, true, 84), (52, true, 76), (53, true, 76), (56, true, 76), (57, true, 76), (59, true, 228), (61, true, 114), (62, true, 126), (63, true, 182), (64, true, 70), (65, true, 14), (66, true, 84), (70, true, 42), (73, true, 84), (74, true, 42), (76, true, 42), (77, true, 38), (78, true, 53), (80, true, 266), (81, true, 266), (82, true, 266), (83, true, 266), (85, true, 266), (86, true, 266), (87, true, 224), (90, true, 266), (91, true, 490)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
