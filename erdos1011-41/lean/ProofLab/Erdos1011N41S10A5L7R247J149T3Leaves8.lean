import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse8)
    (cert := [(33, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (84, false, 1), (85, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse8_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse8)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 3), (9, true, 60), (10, true, 3), (11, true, 60), (12, true, 30), (13, true, 30), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 24), (19, true, 12), (20, true, 27), (21, true, 255), (22, true, 60), (23, true, 3), (24, true, 60), (25, true, 240), (26, true, 60), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 3), (31, true, 63), (32, true, 60), (34, true, 30), (35, true, 30), (36, true, 3), (40, true, 3), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 70), (45, true, 20), (46, true, 3), (47, true, 3), (48, true, 63), (49, true, 10), (50, true, 50), (51, true, 70), (52, true, 10), (53, true, 10), (54, true, 30), (55, true, 40), (56, true, 70), (57, true, 30), (58, true, 60), (59, true, 120), (60, true, 30), (61, true, 30), (62, true, 3), (63, true, 3), (64, true, 63), (65, true, 3), (66, true, 24), (67, true, 12), (68, true, 27), (69, true, 3), (70, true, 63), (71, true, 12), (72, true, 27), (73, true, 24), (74, true, 3), (75, true, 27), (76, true, 30), (77, true, 27), (78, true, 30), (81, false, 240), (84, true, 60), (85, false, 255)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse8_subset r hr


end ProofLab.Erdos1011N41
