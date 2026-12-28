import ProofLab.Erdos1011N41S10A5L5R127J101T8Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t8_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 8 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 8 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t8_sparse2)
    (cert := [(0, true, 357), (1, true, 357), (2, true, 357), (3, true, 357), (4, true, 357), (5, true, 357), (6, true, 357), (7, true, 21), (8, true, 136), (9, true, 136), (10, true, 189), (11, true, 189), (12, true, 189), (13, true, 136), (14, true, 136), (15, true, 34), (16, true, 102), (17, true, 51), (18, true, 85), (19, true, 168), (20, true, 357), (21, true, 357), (22, true, 357), (23, true, 357), (24, true, 357), (25, true, 357), (27, true, 136), (28, true, 189), (29, true, 126), (30, true, 63), (31, true, 168), (32, true, 21), (33, true, 136), (34, true, 136), (35, true, 136), (36, true, 34), (37, true, 102), (38, true, 21), (39, true, 168), (40, true, 189), (41, true, 189), (42, true, 136), (43, true, 136), (44, true, 136), (45, true, 136), (46, true, 357), (47, true, 147), (48, true, 63), (49, true, 119), (50, true, 17), (51, true, 42), (52, true, 168), (53, true, 357), (54, true, 210), (55, true, 357), (59, true, 136), (60, true, 136), (61, true, 51), (62, true, 85), (63, true, 68), (64, true, 68), (65, true, 85), (66, true, 51), (67, true, 68), (68, true, 121), (69, true, 357), (70, true, 357), (71, true, 357), (72, true, 357), (77, true, 2310)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t8_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t8_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 8 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 8 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t8_sparse2)
    (cert := [(26, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (73, false, 1), (76, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t8_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
