import ProofLab.Erdos1011N41S10A6L5StarR125J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 4 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 4 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t4_sparse0)
    (cert := [(2, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 70), (10, true, 20), (12, true, 20), (13, true, 20), (14, true, 6), (15, true, 6), (16, true, 20), (18, true, 20), (19, true, 10), (20, true, 20), (21, true, 20), (22, true, 540), (25, true, 6), (26, true, 6), (29, true, 90), (30, true, 6), (31, true, 6), (33, true, 90), (34, true, 6), (35, true, 14), (36, true, 20), (37, true, 14), (38, true, 14), (39, true, 20), (40, true, 14), (42, true, 6), (43, true, 8), (44, true, 20), (45, true, 20), (46, true, 14), (47, true, 14), (49, true, 20), (50, true, 20), (51, true, 20), (52, true, 10), (53, true, 20), (54, true, 20), (56, true, 90), (58, true, 90), (59, true, 20), (60, true, 20), (62, true, 50), (67, true, 90), (68, true, 6), (69, true, 39), (70, true, 20), (71, true, 20), (72, true, 20), (73, true, 20), (74, true, 20), (75, true, 20), (82, false, 540)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 4 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 4 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t4_sparse0)
    (cert := [(0, true, 30), (1, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 50), (9, true, 30), (11, true, 30), (14, true, 17), (15, true, 17), (16, true, 30), (17, true, 30), (18, true, 20), (23, true, 460), (24, true, 430), (25, true, 17), (26, true, 13), (27, true, 4), (28, true, 80), (30, true, 17), (31, true, 17), (32, true, 80), (34, true, 17), (35, true, 13), (36, true, 30), (37, true, 13), (38, true, 13), (40, true, 13), (41, true, 15), (42, true, 17), (45, true, 30), (46, true, 13), (47, true, 9), (48, true, 30), (49, true, 15), (51, true, 80), (55, true, 80), (57, true, 80), (59, true, 30), (60, true, 30), (61, true, 20), (63, true, 10), (64, true, 30), (65, true, 30), (66, true, 10), (68, true, 17), (69, true, 23), (70, true, 30), (71, true, 460), (72, true, 30), (73, true, 30), (74, true, 30), (75, true, 30), (81, false, 430), (82, true, 460)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
