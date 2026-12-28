import ProofLab.Erdos1011N41S10A5L5R125J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t2_sparse0)
    (cert := [(0, true, 188), (1, true, 22), (3, true, 22), (4, true, 22), (6, true, 22), (7, true, 22), (8, true, 4), (9, true, 22), (10, true, 188), (14, true, 22), (16, true, 22), (17, true, 22), (18, true, 20), (19, true, 18), (21, true, 18), (22, true, 22), (23, true, 20), (27, true, 18), (30, true, 166), (31, true, 346), (34, true, 18), (35, true, 18), (37, true, 42), (39, true, 14), (40, true, 4), (43, true, 18), (44, true, 4), (45, true, 6), (46, true, 4), (48, true, 4), (49, true, 2), (50, true, 40), (53, true, 18), (54, true, 42), (57, true, 18), (61, true, 60), (63, true, 18), (65, true, 22), (66, true, 4), (69, true, 22), (70, true, 12), (72, true, 42), (75, true, 22), (77, true, 20), (80, true, 18), (82, true, 22), (83, true, 2), (85, true, 18), (86, true, 16), (87, true, 8), (89, true, 22), (90, true, 4), (91, true, 10), (92, true, 9), (93, true, 12), (94, true, 22), (95, true, 22), (96, true, 22), (97, false, 166), (98, false, 346)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t2_sparse0)
    (cert := [(1, true, 30), (2, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (11, true, 30), (12, true, 15), (13, true, 15), (15, true, 15), (17, true, 15), (18, true, 70), (19, true, 4), (20, true, 4), (23, true, 30), (24, true, 30), (25, true, 30), (26, true, 10), (28, true, 4), (29, true, 430), (32, true, 30), (33, true, 4), (36, true, 4), (38, true, 100), (41, true, 4), (42, true, 4), (47, true, 4), (51, true, 100), (52, true, 4), (55, true, 100), (56, true, 4), (58, true, 26), (59, true, 26), (60, true, 22), (62, true, 30), (63, true, 4), (64, true, 30), (66, true, 22), (67, true, 30), (68, true, 22), (71, true, 30), (72, true, 30), (73, true, 30), (74, true, 10), (75, true, 30), (76, true, 30), (77, true, 20), (78, true, 16), (79, true, 4), (81, true, 100), (84, true, 4), (86, true, 30), (88, true, 30), (89, true, 26), (91, true, 18), (92, true, 2), (93, true, 48), (94, true, 30), (95, true, 30), (96, true, 30), (98, true, 30), (100, false, 430)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
