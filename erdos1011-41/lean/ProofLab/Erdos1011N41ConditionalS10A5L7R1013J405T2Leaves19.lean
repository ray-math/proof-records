import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Sparse19
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse19)
    (cert := [(0, true, 10), (2, true, 2), (5, true, 2), (6, true, 2), (7, true, 10), (9, true, 2), (10, true, 2), (12, true, 18), (13, true, 2), (14, true, 2), (15, true, 10), (16, true, 5), (19, true, 2), (20, true, 18), (21, true, 2), (22, true, 2), (24, true, 3), (25, true, 3), (27, true, 7), (28, true, 2), (29, true, 3), (30, true, 3), (31, true, 2), (32, true, 7), (33, true, 18), (34, true, 8), (36, true, 6), (37, true, 8), (38, true, 10), (41, true, 3), (43, true, 3), (44, true, 7), (45, true, 2), (46, true, 6), (47, true, 10), (48, true, 5), (49, true, 1), (50, true, 10), (51, true, 3), (52, true, 6), (53, true, 10), (54, true, 10), (55, true, 8), (56, true, 8), (57, true, 10), (58, true, 18), (59, true, 10), (60, true, 10), (61, true, 4), (63, true, 18), (66, true, 10), (67, true, 10), (68, false, 8), (70, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse19_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse19)
    (cert := [(0, true, 10), (1, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 6), (8, true, 2), (11, true, 2), (12, true, 16), (15, true, 10), (16, true, 7), (17, true, 2), (18, true, 2), (20, true, 18), (21, true, 2), (22, true, 10), (23, true, 2), (24, true, 3), (25, true, 3), (26, true, 2), (27, true, 7), (29, true, 3), (30, true, 3), (31, true, 2), (32, true, 7), (33, true, 24), (34, true, 8), (35, true, 6), (39, true, 8), (40, true, 2), (41, true, 3), (42, true, 10), (43, true, 3), (44, true, 3), (45, true, 6), (46, true, 6), (47, true, 10), (48, true, 5), (49, true, 1), (50, true, 10), (51, true, 3), (52, true, 10), (53, true, 10), (54, true, 2), (55, true, 10), (56, true, 18), (57, true, 8), (58, true, 16), (59, true, 18), (60, true, 10), (62, true, 4), (63, true, 24), (64, false, 2), (65, false, 8), (66, true, 10), (67, true, 10), (68, false, 8), (69, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse19_subset r hr

end ProofLab.Erdos1011N41
