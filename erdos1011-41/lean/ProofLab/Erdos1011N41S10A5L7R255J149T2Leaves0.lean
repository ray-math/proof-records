import ProofLab.Erdos1011N41S10A5L7R255J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse0)
    (cert := [(0, true, 168), (1, true, 168), (2, true, 168), (3, true, 168), (4, true, 168), (5, true, 24), (6, true, 314), (7, true, 168), (8, true, 61), (9, true, 70), (10, true, 84), (11, true, 144), (12, true, 24), (13, true, 168), (14, true, 168), (15, true, 168), (16, true, 168), (17, true, 168), (18, true, 14), (19, true, 98), (20, true, 84), (21, true, 84), (22, true, 98), (23, true, 84), (24, true, 84), (25, true, 98), (26, true, 98), (27, true, 28), (28, true, 70), (29, true, 70), (30, true, 70), (31, true, 140), (32, true, 714), (33, true, 84), (34, true, 1584), (35, true, 84), (36, true, 98), (37, true, 84), (38, true, 84), (39, true, 98), (40, true, 98), (41, true, 98), (42, true, 280), (43, true, 230), (44, true, 36), (45, true, 98), (46, true, 266), (47, true, 84), (48, true, 84), (49, true, 98), (50, true, 98), (51, true, 280), (52, true, 145), (53, true, 121), (54, true, 229), (55, true, 168), (62, true, 85), (63, true, 85), (64, true, 96), (65, true, 1), (66, true, 168), (67, true, 84), (68, true, 28), (69, true, 70), (70, true, 98), (71, true, 280), (72, true, 98), (73, true, 280), (74, true, 280), (75, true, 84), (76, true, 7), (77, true, 168), (78, true, 168), (79, false, 714), (80, false, 1584), (81, false, 397), (82, false, 169), (83, false, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse0)
    (cert := [(54, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (81, false, 1), (83, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse0_subset r hr


end ProofLab.Erdos1011N41
