import ProofLab.Erdos1011N41S10A5L5R255J101T4Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t4_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t4_sparse7)
    (cert := [(27, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (72, false, 1), (73, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t4_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t4_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t4_sparse7)
    (cert := [(0, true, 88), (1, true, 62), (2, true, 88), (3, true, 26), (4, true, 88), (5, true, 24), (6, true, 62), (7, true, 64), (8, true, 26), (9, true, 88), (10, true, 88), (11, true, 88), (12, true, 88), (13, true, 52), (14, true, 36), (15, true, 34), (16, true, 12), (17, true, 12), (18, true, 12), (19, true, 88), (20, true, 14), (21, true, 20), (22, true, 12), (23, true, 12), (24, true, 12), (25, true, 12), (26, true, 116), (28, true, 192), (29, true, 88), (33, true, 88), (34, true, 34), (35, true, 12), (36, true, 64), (37, true, 70), (38, true, 58), (39, true, 76), (40, true, 18), (41, true, 6), (42, true, 76), (43, true, 58), (44, true, 24), (45, true, 74), (46, true, 48), (47, true, 54), (48, true, 68), (49, true, 122), (50, true, 88), (51, true, 34), (52, true, 52), (53, true, 76), (54, true, 6), (55, true, 6), (56, true, 18), (57, true, 24), (58, true, 12), (59, true, 24), (60, true, 12), (61, true, 12), (62, true, 49), (63, true, 88), (64, true, 62), (65, true, 64), (66, true, 26), (67, true, 52), (69, false, 116), (72, true, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t4_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
