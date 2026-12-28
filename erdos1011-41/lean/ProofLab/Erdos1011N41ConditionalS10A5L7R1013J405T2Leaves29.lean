import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Sparse29
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf58 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse29)
    (cert := [(0, true, 4), (6, true, 4), (8, true, 1), (9, true, 9), (10, true, 4), (11, true, 3), (14, true, 3), (15, true, 9), (16, true, 2), (19, true, 1), (20, true, 1), (22, true, 3), (23, true, 1), (24, true, 1), (26, true, 3), (27, true, 5), (29, true, 2), (30, true, 4), (31, true, 9), (33, true, 1), (34, true, 4), (35, true, 1), (36, true, 3), (38, true, 5), (40, true, 2), (41, true, 4), (42, true, 2), (43, true, 4), (44, true, 1), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 7), (50, true, 4), (51, true, 9), (52, true, 4), (53, true, 4), (55, true, 2), (58, true, 13), (59, true, 4), (60, true, 4), (61, false, 5), (62, false, 5), (63, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse29_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf59 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse29)
    (cert := [(0, true, 7), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 4), (5, true, 1), (6, true, 5), (7, true, 1), (9, true, 12), (10, true, 7), (11, true, 5), (12, true, 1), (13, true, 1), (15, true, 13), (17, true, 1), (18, true, 1), (19, true, 2), (20, true, 2), (21, true, 1), (22, true, 5), (23, true, 2), (24, true, 2), (25, true, 1), (26, true, 5), (27, true, 6), (28, true, 4), (30, true, 7), (31, true, 13), (32, true, 4), (33, true, 2), (34, true, 7), (35, true, 2), (36, true, 1), (37, true, 5), (39, true, 7), (40, true, 4), (41, true, 7), (42, true, 4), (44, true, 2), (45, true, 7), (46, true, 6), (47, true, 2), (48, true, 7), (49, true, 13), (50, true, 6), (51, true, 12), (52, true, 7), (53, true, 7), (54, true, 3), (57, false, 4), (58, true, 20), (59, true, 7), (60, true, 7), (61, false, 6), (62, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse29_subset r hr

end ProofLab.Erdos1011N41
