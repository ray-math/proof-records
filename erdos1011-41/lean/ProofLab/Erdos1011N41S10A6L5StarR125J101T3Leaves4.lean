import ProofLab.Erdos1011N41S10A6L5StarR125J101T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t3_sparse4)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (4, true, 460), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 50), (9, true, 30), (10, true, 30), (13, true, 14), (15, true, 14), (16, true, 10), (17, true, 30), (18, true, 30), (20, true, 10), (21, true, 430), (22, true, 460), (23, true, 460), (24, true, 430), (28, true, 14), (30, true, 14), (32, true, 80), (34, true, 14), (36, true, 12), (38, true, 2), (39, true, 80), (42, true, 14), (43, true, 30), (44, true, 16), (45, true, 2), (47, true, 16), (48, true, 30), (50, true, 14), (51, true, 4), (52, true, 30), (53, true, 30), (54, true, 30), (61, true, 80), (62, true, 80), (64, true, 20), (65, true, 30), (66, true, 30), (68, true, 30), (69, true, 30), (70, true, 20), (72, true, 80), (74, true, 7), (75, true, 33), (76, true, 30), (77, true, 30), (78, true, 460), (79, true, 30), (80, true, 30), (81, true, 30), (83, true, 1350), (84, false, 430)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t3_sparse4)
    (cert := [(0, true, 20), (1, true, 20), (3, true, 20), (4, true, 20), (6, true, 20), (7, true, 20), (8, true, 50), (9, true, 20), (11, true, 20), (12, true, 20), (13, true, 6), (14, true, 6), (16, true, 10), (18, true, 20), (19, true, 20), (20, true, 20), (23, true, 20), (25, true, 20), (26, true, 20), (27, true, 460), (29, true, 6), (31, true, 6), (33, true, 70), (35, true, 6), (37, true, 6), (40, true, 70), (41, true, 6), (43, true, 20), (44, true, 14), (45, true, 14), (46, true, 20), (48, true, 8), (49, true, 6), (51, true, 14), (52, true, 20), (53, true, 8), (54, true, 14), (55, true, 6), (56, true, 14), (57, true, 10), (58, true, 20), (59, true, 20), (60, true, 20), (63, true, 70), (67, true, 70), (68, true, 20), (71, true, 50), (73, true, 70), (74, true, 3), (75, true, 32), (76, true, 20), (77, true, 20), (78, true, 20), (79, true, 20), (80, true, 20), (81, true, 20), (83, true, 20), (84, true, 40), (85, false, 460)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
