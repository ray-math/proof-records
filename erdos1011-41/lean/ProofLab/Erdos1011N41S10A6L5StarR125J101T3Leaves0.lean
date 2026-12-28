import ProofLab.Erdos1011N41S10A6L5StarR125J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t3_sparse0)
    (cert := [(2, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 50), (11, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 8), (17, true, 8), (20, true, 20), (21, true, 20), (22, true, 10), (23, true, 20), (24, true, 460), (27, true, 8), (29, true, 2), (30, true, 6), (33, true, 70), (35, true, 8), (36, true, 8), (38, true, 70), (39, true, 8), (40, true, 10), (41, true, 12), (42, true, 20), (43, true, 20), (44, true, 4), (46, true, 12), (47, true, 8), (48, true, 20), (49, true, 6), (50, true, 12), (51, true, 20), (53, true, 20), (54, true, 20), (55, true, 20), (56, true, 10), (57, true, 20), (59, true, 70), (61, true, 70), (62, true, 20), (65, true, 50), (70, true, 70), (71, true, 4), (72, true, 31), (73, true, 20), (74, true, 20), (75, true, 20), (76, true, 20), (77, true, 20), (78, true, 20), (84, false, 460)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t3_sparse0)
    (cert := [(0, true, 60), (1, true, 60), (3, true, 60), (4, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 100), (10, true, 60), (12, true, 60), (16, true, 34), (17, true, 26), (18, true, 8), (19, true, 60), (20, true, 60), (22, true, 40), (25, true, 920), (26, true, 860), (28, true, 34), (29, true, 26), (31, true, 8), (32, true, 160), (34, true, 34), (36, true, 34), (37, true, 160), (39, true, 34), (42, true, 60), (43, true, 60), (45, true, 48), (46, true, 26), (47, true, 34), (48, true, 60), (49, true, 26), (50, true, 18), (51, true, 60), (52, true, 12), (53, true, 18), (55, true, 160), (58, true, 160), (60, true, 160), (62, true, 60), (63, true, 60), (64, true, 40), (66, true, 60), (67, true, 20), (68, true, 60), (69, true, 20), (71, true, 17), (72, true, 63), (73, true, 60), (74, true, 920), (75, true, 60), (76, true, 60), (77, true, 60), (78, true, 60), (83, false, 860), (84, true, 920)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
