import ProofLab.Erdos1011N41S10A5L5R125J101T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t3_sparse6)
    (cert := [(0, true, 170), (1, true, 130), (2, true, 170), (3, true, 170), (4, true, 170), (5, true, 30), (6, true, 130), (7, true, 10), (8, true, 170), (9, true, 170), (10, true, 140), (11, true, 170), (12, true, 40), (13, true, 40), (14, true, 40), (15, true, 71), (16, true, 28), (17, true, 43), (18, true, 40), (19, true, 40), (20, true, 40), (21, true, 40), (22, true, 20), (23, true, 20), (24, true, 170), (29, true, 170), (30, true, 170), (31, true, 170), (32, true, 40), (33, true, 71), (34, true, 71), (35, true, 30), (36, true, 10), (37, true, 40), (38, true, 40), (39, true, 40), (40, true, 40), (41, true, 30), (42, true, 41), (43, true, 71), (44, true, 40), (45, true, 40), (46, true, 40), (47, true, 40), (48, true, 40), (49, true, 40), (50, true, 71), (51, true, 99), (52, true, 13), (53, true, 129), (54, true, 56), (55, true, 15), (56, true, 40), (57, true, 31), (58, true, 170), (59, true, 40), (60, true, 40), (61, true, 40), (62, true, 30), (63, true, 10), (64, true, 40), (65, true, 40), (66, true, 40), (67, true, 13), (68, true, 45), (69, true, 27), (70, true, 170), (71, true, 170), (72, true, 170), (73, true, 170), (74, true, 170), (75, true, 170), (79, true, 510), (80, true, 170)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t3_sparse6)
    (cert := [(25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (77, false, 1), (78, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
