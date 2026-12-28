import ProofLab.Erdos1011N41S10A6L5StarR125J101T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 4 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 4 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t4_sparse1)
    (cert := [(0, true, 22), (1, true, 24), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 2), (7, true, 13), (8, true, 16), (9, true, 20), (10, true, 6), (11, true, 12), (12, true, 14), (13, true, 24), (14, true, 2), (19, true, 24), (20, true, 24), (21, true, 16), (22, true, 10), (23, true, 24), (24, true, 2), (25, true, 20), (26, true, 6), (27, true, 12), (28, true, 14), (29, true, 10), (30, true, 16), (31, true, 24), (32, true, 2), (33, true, 2), (34, true, 24), (35, true, 4), (36, true, 24), (37, true, 24), (38, true, 24), (39, true, 2), (40, true, 24), (41, true, 4), (42, true, 24), (43, true, 24), (44, true, 2), (45, true, 22), (46, true, 4), (47, true, 2), (48, true, 24), (49, true, 2), (50, true, 24), (51, true, 11), (52, true, 4), (53, true, 11), (54, true, 13), (55, true, 2), (56, true, 24), (57, true, 24), (58, true, 24), (59, true, 24), (60, true, 24), (66, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 4 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 4 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t4_sparse1)
    (cert := [(15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (62, false, 1), (65, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
