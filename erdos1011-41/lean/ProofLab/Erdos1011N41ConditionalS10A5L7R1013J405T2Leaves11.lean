import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Sparse11
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse11)
    (cert := [(0, true, 15), (2, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (9, true, 15), (11, true, 1), (12, true, 1), (14, true, 15), (16, true, 10), (19, true, 7), (20, true, 1), (21, true, 1), (22, true, 15), (23, true, 7), (27, true, 4), (28, true, 4), (30, true, 11), (31, true, 1), (32, true, 4), (33, true, 4), (34, true, 1), (35, true, 11), (37, true, 8), (38, true, 15), (39, true, 15), (40, true, 15), (41, true, 4), (42, true, 15), (43, true, 4), (44, true, 10), (45, true, 2), (46, true, 13), (48, true, 8), (49, true, 15), (50, true, 15), (51, true, 8), (53, true, 4), (54, true, 12), (55, true, 15), (56, true, 15), (57, true, 15), (58, true, 7), (59, true, 15), (60, true, 15), (61, true, 15), (62, true, 15), (63, true, 7), (67, true, 15), (68, true, 15), (70, true, 45), (71, false, 13), (72, true, 15)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse11_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse11)
    (cert := [(0, true, 6), (1, true, 2), (3, true, 1), (4, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (13, true, 1), (14, true, 4), (15, true, 2), (16, true, 4), (17, true, 2), (18, true, 1), (21, true, 1), (22, true, 6), (24, true, 2), (25, true, 2), (26, true, 1), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 4), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 4), (36, true, 4), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 2), (42, true, 6), (43, true, 2), (44, true, 3), (45, true, 3), (47, true, 6), (48, true, 4), (49, true, 4), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 6), (55, true, 5), (57, true, 6), (58, true, 6), (59, true, 4), (60, true, 5), (61, true, 5), (62, true, 6), (64, true, 2), (67, true, 6), (68, true, 4), (70, true, 12), (71, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse11_subset r hr

end ProofLab.Erdos1011N41
