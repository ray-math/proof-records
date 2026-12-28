import ProofLab.Erdos1011N41S10A6L5StarR125J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t3_sparse2)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 22), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 2), (8, true, 5), (10, true, 2), (11, true, 24), (12, true, 2), (14, true, 24), (16, true, 24), (17, true, 2), (18, true, 24), (19, true, 24), (20, true, 24), (23, true, 24), (24, true, 24), (25, true, 2), (27, true, 24), (29, true, 2), (32, true, 24), (33, true, 2), (34, true, 4), (36, true, 22), (37, true, 2), (38, true, 24), (41, true, 8), (42, true, 18), (44, true, 24), (45, true, 2), (49, true, 6), (50, true, 22), (51, true, 24), (52, true, 2), (53, true, 24), (54, true, 10), (55, true, 20), (56, true, 22), (59, true, 15), (60, true, 11), (61, true, 24), (62, true, 2), (64, true, 22), (65, true, 4), (66, true, 24), (67, true, 2), (68, true, 9), (70, true, 17), (71, true, 13), (73, true, 24), (74, true, 24), (75, true, 24), (76, true, 2), (77, true, 24), (78, true, 24), (83, true, 24), (84, true, 48), (86, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t3_sparse2)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (8, true, 10), (9, true, 9), (13, true, 9), (15, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (26, true, 9), (28, true, 2), (29, true, 1), (30, true, 1), (31, true, 5), (33, true, 10), (35, true, 9), (38, true, 1), (39, true, 8), (40, true, 10), (43, true, 1), (44, true, 1), (46, true, 5), (47, true, 2), (48, true, 1), (49, true, 10), (50, true, 8), (52, true, 9), (55, true, 9), (57, true, 10), (58, true, 10), (62, true, 10), (63, true, 10), (66, true, 10), (69, true, 10), (71, true, 4), (72, true, 1), (73, true, 10), (74, true, 10), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 10), (83, true, 10), (84, true, 20), (85, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
