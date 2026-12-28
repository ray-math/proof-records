import ProofLab.Erdos1011N41S10A5L7R255J149T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t4_sparse2)
    (cert := [(0, true, 86), (1, true, 86), (2, true, 84), (3, true, 86), (4, true, 86), (5, true, 86), (6, true, 24), (7, true, 2), (8, true, 24), (9, true, 40), (10, true, 62), (11, true, 62), (12, true, 46), (13, true, 86), (14, true, 86), (15, true, 8), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 20), (20, true, 54), (21, true, 40), (22, true, 48), (26, true, 86), (27, true, 20), (28, true, 86), (29, true, 20), (30, true, 20), (31, true, 86), (32, true, 86), (33, true, 8), (34, true, 66), (35, true, 44), (36, true, 4), (37, true, 66), (38, true, 48), (39, true, 22), (40, true, 18), (41, true, 70), (42, true, 24), (43, true, 52), (44, true, 62), (45, true, 26), (46, true, 14), (47, true, 40), (48, true, 20), (49, true, 114), (50, true, 40), (51, true, 40), (52, true, 20), (53, true, 94), (54, true, 16), (55, true, 78), (56, true, 8), (57, true, 86), (58, true, 20), (59, true, 27), (60, true, 2), (61, true, 46), (62, true, 86), (63, true, 86), (64, false, 48), (68, true, 86), (69, true, 66), (70, true, 86)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t4_sparse2)
    (cert := [(22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (64, false, 1), (67, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
