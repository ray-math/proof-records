import ProofLab.Erdos1011N41S10A6L5StarR125J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t3_sparse1)
    (cert := [(1, true, 60), (2, true, 60), (4, true, 60), (5, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 80), (10, true, 60), (12, true, 20), (14, true, 40), (17, true, 38), (20, true, 22), (21, true, 16), (22, true, 20), (23, true, 60), (24, true, 60), (27, true, 60), (28, true, 820), (29, true, 760), (35, true, 38), (37, true, 22), (38, true, 16), (39, true, 140), (41, true, 38), (44, true, 38), (45, true, 140), (48, true, 38), (50, true, 60), (51, true, 60), (52, true, 36), (54, true, 22), (55, true, 38), (57, true, 60), (59, true, 22), (60, true, 6), (61, true, 60), (62, true, 24), (63, true, 6), (64, true, 140), (68, true, 140), (69, true, 60), (70, true, 40), (71, true, 40), (73, true, 60), (74, true, 60), (75, true, 20), (76, true, 140), (78, true, 19), (79, true, 51), (80, true, 60), (81, true, 60), (82, true, 60), (83, true, 820), (84, true, 60), (85, true, 60), (90, true, 880), (91, false, 760)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t3_sparse1)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 6), (5, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (11, true, 2), (13, true, 2), (14, true, 10), (15, true, 10), (16, true, 10), (18, true, 6), (19, true, 2), (21, true, 4), (24, true, 4), (25, true, 8), (26, true, 8), (27, true, 10), (30, true, 10), (31, true, 130), (32, true, 120), (33, true, 2), (34, true, 4), (36, true, 6), (40, true, 20), (42, true, 4), (43, true, 2), (44, true, 6), (46, true, 20), (47, true, 6), (49, true, 8), (51, true, 10), (53, true, 8), (56, true, 6), (57, true, 2), (58, true, 4), (59, true, 10), (61, true, 10), (65, true, 20), (66, true, 10), (67, true, 10), (72, true, 20), (73, true, 10), (74, true, 10), (77, true, 20), (78, true, 3), (79, true, 7), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 130), (85, true, 10), (90, true, 10), (91, true, 140), (93, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
