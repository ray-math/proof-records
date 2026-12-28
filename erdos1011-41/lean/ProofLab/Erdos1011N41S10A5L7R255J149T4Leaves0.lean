import ProofLab.Erdos1011N41S10A5L7R255J149T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t4_sparse0)
    (cert := [(0, true, 20), (1, true, 20), (3, true, 20), (5, true, 20), (6, true, 20), (9, true, 20), (11, true, 20), (12, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 70), (18, true, 20), (19, true, 20), (20, true, 20), (21, true, 30), (22, true, 40), (23, true, 340), (27, true, 90), (29, true, 45), (30, true, 45), (32, true, 23), (33, true, 23), (34, true, 44), (37, true, 90), (39, true, 45), (40, true, 45), (42, true, 25), (43, true, 25), (44, true, 63), (45, true, 23), (46, true, 4), (47, true, 3), (48, true, 3), (49, true, 90), (52, true, 90), (55, true, 20), (56, true, 20), (57, true, 30), (58, true, 20), (59, true, 45), (60, true, 20), (61, true, 20), (62, true, 20), (63, true, 20), (64, false, 40), (68, false, 340)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t4_sparse0)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (10, true, 10), (13, true, 10), (15, true, 10), (16, true, 10), (17, true, 20), (19, true, 10), (20, true, 10), (21, true, 10), (24, true, 10), (25, true, 110), (26, true, 10), (28, true, 30), (29, true, 14), (30, true, 14), (31, true, 2), (32, true, 14), (33, true, 14), (34, true, 2), (35, true, 4), (36, true, 4), (38, true, 30), (39, true, 10), (40, true, 10), (41, true, 10), (44, true, 10), (45, true, 20), (50, true, 30), (51, true, 10), (53, true, 10), (54, true, 10), (55, true, 30), (59, true, 15), (62, true, 10), (68, true, 10), (69, false, 10), (70, false, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
