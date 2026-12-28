import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Sparse21
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse21)
    (cert := [(0, true, 6), (2, true, 1), (3, true, 1), (5, true, 1), (6, true, 5), (8, true, 1), (9, true, 1), (10, true, 7), (11, true, 1), (12, true, 1), (13, true, 5), (14, true, 1), (16, true, 7), (17, true, 1), (18, true, 7), (19, true, 1), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 4), (25, true, 2), (26, true, 2), (27, true, 1), (28, true, 5), (29, true, 7), (30, true, 12), (31, true, 4), (34, true, 6), (35, true, 2), (36, true, 2), (37, true, 1), (38, true, 5), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 3), (44, true, 4), (45, true, 7), (46, true, 7), (47, true, 2), (48, true, 7), (49, true, 6), (50, true, 7), (51, true, 7), (52, true, 1), (53, true, 6), (54, true, 7), (55, true, 13), (56, true, 7), (58, true, 3), (61, false, 6), (62, true, 7), (64, true, 19), (65, true, 11), (67, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse21_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse21)
    (cert := [(0, true, 7), (1, true, 1), (4, true, 1), (5, true, 1), (6, true, 7), (7, true, 1), (8, true, 1), (10, true, 7), (11, true, 1), (12, true, 1), (13, true, 4), (15, true, 1), (16, true, 7), (17, true, 1), (18, true, 1), (20, true, 2), (21, true, 2), (23, true, 5), (24, true, 1), (25, true, 2), (26, true, 2), (27, true, 1), (28, true, 5), (29, true, 7), (30, true, 7), (31, true, 4), (32, true, 6), (33, true, 7), (35, true, 2), (36, true, 2), (37, true, 5), (38, true, 1), (39, true, 4), (40, true, 4), (42, true, 6), (43, true, 3), (44, true, 1), (46, true, 7), (47, true, 2), (48, true, 5), (49, true, 7), (50, true, 7), (51, true, 6), (52, true, 1), (53, true, 7), (54, true, 7), (55, true, 7), (56, true, 7), (57, true, 3), (62, true, 7), (64, true, 14), (65, true, 10), (66, true, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse21_subset r hr

end ProofLab.Erdos1011N41
