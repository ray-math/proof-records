import ProofLab.Erdos1011N41S10A6L5StarR125J101T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 4 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 4 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t4_sparse3)
    (cert := [(0, true, 3), (1, true, 3), (3, true, 40), (4, true, 3), (5, true, 3), (6, true, 5), (7, true, 1), (8, true, 2), (9, true, 3), (10, true, 1), (11, true, 1), (12, true, 2), (13, true, 2), (14, true, 3), (15, true, 3), (17, true, 37), (18, true, 40), (19, true, 40), (20, true, 37), (24, true, 2), (26, true, 2), (27, true, 8), (30, true, 2), (31, true, 1), (33, true, 1), (35, true, 8), (36, true, 2), (38, true, 3), (39, true, 1), (40, true, 3), (41, true, 3), (42, true, 2), (43, true, 2), (44, true, 1), (45, true, 3), (46, true, 3), (47, true, 1), (49, true, 8), (51, true, 8), (52, true, 1), (53, true, 3), (54, true, 3), (55, true, 1), (56, true, 3), (57, true, 3), (58, true, 2), (60, true, 8), (62, true, 2), (63, true, 2), (64, true, 3), (65, true, 3), (66, true, 40), (67, true, 3), (68, true, 3), (69, true, 3), (71, true, 117), (72, false, 37)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 4 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 4 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t4_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (8, true, 1), (9, true, 2), (10, true, 2), (12, true, 2), (16, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 2), (26, true, 2), (28, true, 1), (29, true, 1), (30, true, 2), (32, true, 2), (34, true, 2), (37, true, 2), (38, true, 2), (40, true, 2), (42, true, 2), (45, true, 2), (46, true, 2), (48, true, 2), (50, true, 2), (52, true, 2), (57, true, 2), (59, true, 2), (61, true, 1), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (72, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
