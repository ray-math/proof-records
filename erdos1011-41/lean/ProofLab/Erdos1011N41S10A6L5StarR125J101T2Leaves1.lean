import ProofLab.Erdos1011N41S10A6L5StarR125J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t2_sparse1)
    (cert := [(0, true, 2), (1, true, 27), (2, true, 2), (3, true, 2), (5, true, 2), (9, true, 2), (10, true, 2), (11, true, 4), (12, true, 1), (13, true, 2), (15, true, 4), (16, true, 2), (18, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 59), (26, true, 57), (27, true, 2), (28, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (35, true, 6), (36, true, 25), (41, true, 6), (45, true, 6), (46, true, 6), (48, true, 6), (49, true, 3), (52, true, 9), (55, true, 6), (57, true, 12), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 2), (64, true, 2), (65, true, 1), (66, true, 1), (68, true, 2), (69, true, 2), (71, true, 2), (72, true, 3), (73, true, 2), (74, true, 59), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 59), (80, false, 57), (81, false, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t2_sparse1)
    (cert := [(0, true, 12), (2, true, 12), (3, true, 12), (4, true, 10), (5, true, 12), (6, true, 10), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 2), (12, true, 12), (14, true, 12), (16, true, 14), (17, true, 12), (19, true, 2), (22, true, 2), (23, true, 12), (25, true, 72), (26, true, 60), (28, true, 2), (29, true, 12), (32, true, 4), (33, true, 10), (34, true, 10), (35, true, 4), (37, true, 12), (38, true, 12), (39, true, 59), (40, true, 47), (42, true, 14), (43, true, 12), (44, true, 2), (46, true, 14), (47, true, 14), (50, true, 19), (51, true, 9), (53, true, 6), (54, true, 8), (56, true, 12), (58, true, 12), (59, true, 4), (60, true, 14), (61, true, 14), (62, true, 14), (63, true, 12), (64, true, 2), (67, true, 2), (70, true, 12), (72, true, 7), (73, true, 12), (74, true, 72), (75, true, 12), (76, true, 2), (77, true, 12), (78, true, 12), (79, true, 72), (80, false, 60), (81, true, 83), (82, false, 47)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
