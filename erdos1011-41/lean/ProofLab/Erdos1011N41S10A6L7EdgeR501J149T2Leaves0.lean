import ProofLab.Erdos1011N41S10A6L7EdgeR501J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse0)
    (cert := [(0, true, 6), (2, true, 6), (5, true, 6), (6, true, 2), (8, true, 6), (9, true, 2), (10, true, 2), (11, true, 4), (12, true, 2), (14, true, 4), (15, true, 6), (16, true, 2), (17, true, 6), (18, true, 4), (19, true, 4), (20, true, 6), (21, true, 6), (22, true, 2), (23, true, 2), (24, true, 2), (27, true, 4), (28, true, 6), (29, true, 2), (30, true, 48), (32, true, 10), (35, true, 2), (36, true, 2), (38, true, 6), (39, true, 2), (41, true, 4), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 4), (46, true, 6), (47, true, 10), (50, true, 6), (51, true, 4), (53, true, 4), (54, true, 6), (55, true, 10), (57, true, 6), (58, true, 2), (59, true, 2), (60, true, 6), (61, true, 4), (62, true, 20), (65, true, 2), (67, true, 2), (68, true, 2), (69, true, 4), (70, true, 6), (72, true, 2), (73, true, 2), (74, true, 3), (75, true, 6), (76, true, 2), (77, true, 6), (80, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse0)
    (cert := [(1, true, 4), (2, true, 3), (3, true, 3), (4, true, 4), (6, true, 6), (7, true, 5), (8, true, 8), (11, true, 8), (13, true, 6), (14, true, 8), (15, true, 8), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 24), (22, true, 8), (23, true, 2), (24, true, 2), (25, true, 5), (26, true, 3), (27, true, 8), (29, true, 2), (31, true, 72), (33, true, 16), (34, true, 2), (37, true, 2), (38, true, 4), (39, true, 4), (40, true, 2), (41, true, 8), (42, true, 2), (43, true, 2), (44, true, 4), (45, true, 6), (46, true, 8), (48, true, 16), (49, true, 16), (50, true, 8), (52, true, 8), (54, true, 16), (55, true, 8), (56, true, 8), (57, true, 8), (58, true, 8), (60, true, 16), (63, true, 32), (64, true, 2), (66, true, 2), (70, true, 18), (71, true, 2), (73, true, 2), (74, true, 6), (75, true, 1), (77, true, 8), (78, true, 8), (79, true, 8), (82, false, 16), (90, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
