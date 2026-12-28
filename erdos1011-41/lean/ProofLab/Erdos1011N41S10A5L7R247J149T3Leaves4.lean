import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(885, (1 : Int))], some (1 : Int), none⟩, ⟨[(888, (1 : Int))], some (1 : Int), none⟩, ⟨[(889, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(885, (1 : Int))], some (1 : Int), none⟩, ⟨[(888, (1 : Int))], some (1 : Int), none⟩, ⟨[(889, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse4)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 30), (8, true, 32), (9, true, 10), (10, true, 10), (11, true, 32), (13, true, 12), (14, true, 18), (15, true, 12), (16, true, 12), (17, true, 12), (18, true, 12), (19, true, 6), (20, true, 132), (22, true, 20), (23, true, 22), (24, true, 42), (26, true, 186), (27, true, 42), (28, true, 42), (33, true, 42), (35, true, 30), (36, true, 2), (37, true, 52), (38, true, 42), (40, true, 22), (41, true, 52), (42, true, 10), (44, true, 40), (45, true, 52), (46, true, 30), (47, true, 42), (48, true, 84), (49, true, 12), (50, true, 30), (52, true, 42), (53, true, 12), (55, true, 18), (56, true, 12), (58, true, 42), (60, true, 12), (62, true, 12), (63, true, 6), (64, true, 12), (65, true, 21), (66, true, 12), (67, true, 12), (68, true, 12), (71, false, 186), (79, false, 42), (80, false, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(885, (1 : Int))], some (1 : Int), none⟩, ⟨[(888, (1 : Int))], some (1 : Int), none⟩, ⟨[(889, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(885, (1 : Int))], some (1 : Int), none⟩, ⟨[(888, (1 : Int))], some (1 : Int), none⟩, ⟨[(889, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse4)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 12), (8, true, 14), (9, true, 4), (11, true, 10), (12, true, 8), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 18), (21, true, 60), (22, true, 2), (23, true, 16), (24, true, 16), (25, true, 2), (26, true, 78), (27, true, 18), (29, true, 6), (30, true, 6), (31, true, 6), (32, true, 54), (33, true, 12), (34, true, 6), (37, true, 36), (38, true, 16), (39, true, 2), (40, true, 2), (41, true, 8), (43, true, 26), (44, true, 10), (45, true, 16), (46, true, 12), (47, true, 18), (48, true, 36), (49, true, 6), (50, true, 12), (51, true, 18), (53, true, 6), (54, true, 6), (56, true, 6), (57, true, 18), (59, true, 6), (61, true, 6), (63, true, 6), (65, true, 9), (66, true, 6), (67, true, 6), (68, true, 6), (71, false, 78), (73, false, 54), (79, false, 18), (80, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse4_subset r hr


end ProofLab.Erdos1011N41
