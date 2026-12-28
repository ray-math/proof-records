import ProofLab.Erdos1011N41S10A6L5StarR255J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t2_sparse4)
    (cert := [(0, true, 118), (1, true, 78), (3, true, 78), (4, true, 78), (5, true, 78), (8, true, 42), (10, true, 36), (11, true, 78), (13, true, 78), (14, true, 78), (17, true, 78), (19, true, 78), (20, true, 12), (21, true, 12), (22, true, 12), (23, true, 14), (24, true, 52), (25, true, 12), (26, true, 118), (27, true, 12), (28, true, 118), (29, true, 12), (30, true, 12), (31, true, 78), (32, true, 52), (34, true, 66), (35, true, 12), (36, true, 24), (37, true, 66), (38, true, 24), (39, true, 66), (40, true, 18), (41, true, 6), (42, true, 24), (43, true, 66), (44, true, 24), (45, true, 40), (52, true, 66), (53, true, 104), (55, true, 40), (58, true, 90), (59, true, 24), (60, true, 24), (61, true, 12), (62, true, 78), (63, true, 42), (64, true, 66), (65, true, 66), (66, true, 28), (67, true, 12), (68, true, 12), (69, true, 27), (71, true, 40), (72, true, 78), (73, true, 118), (74, true, 78), (75, true, 78), (76, true, 118), (77, true, 118), (78, true, 78), (79, true, 52), (80, false, 66), (81, false, 106), (82, false, 66), (83, true, 256)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t2_sparse4)
    (cert := [(0, true, 14), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 2), (14, true, 2), (15, true, 1), (16, true, 2), (18, true, 2), (19, true, 2), (24, true, 4), (28, true, 12), (33, true, 4), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (42, true, 2), (43, true, 2), (45, true, 14), (46, true, 16), (47, true, 16), (48, true, 2), (49, true, 16), (50, true, 16), (51, true, 14), (52, true, 4), (54, true, 8), (56, true, 2), (57, true, 2), (69, true, 2), (70, true, 2), (71, true, 14), (73, true, 16), (74, true, 2), (77, true, 12), (80, false, 4), (81, false, 18), (82, true, 76)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
