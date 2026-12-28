import ProofLab.Erdos1011N41S10A6L5StarR125J101T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t3_sparse5)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 6), (13, true, 6), (14, true, 10), (15, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 120), (21, true, 110), (23, true, 6), (25, true, 6), (27, true, 20), (28, true, 6), (29, true, 6), (31, true, 20), (32, true, 6), (33, true, 4), (34, true, 10), (35, true, 4), (37, true, 4), (38, true, 4), (39, true, 2), (40, true, 4), (41, true, 4), (42, true, 10), (43, true, 2), (44, true, 10), (45, true, 20), (47, true, 20), (49, true, 20), (52, true, 10), (53, true, 10), (54, true, 10), (55, true, 10), (57, true, 3), (58, true, 7), (59, true, 10), (60, true, 120), (61, true, 10), (62, true, 10), (63, true, 10), (64, true, 10), (66, true, 20), (67, true, 10), (68, true, 120), (69, false, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t3_sparse5)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (11, true, 1), (12, true, 2), (13, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (26, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (32, true, 2), (34, true, 2), (36, true, 2), (39, true, 2), (42, true, 2), (44, true, 2), (46, true, 2), (48, true, 2), (50, true, 1), (51, true, 1), (52, true, 2), (56, true, 2), (57, true, 1), (59, true, 2), (60, true, 2), (61, true, 2), (63, true, 2), (66, true, 4), (67, true, 2), (68, true, 2), (69, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
