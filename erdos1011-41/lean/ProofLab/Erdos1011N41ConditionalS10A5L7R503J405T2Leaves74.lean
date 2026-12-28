import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Sparse74
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf148 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse74)
    (cert := [(1, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (8, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (15, true, 4), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (24, true, 2), (25, true, 24), (26, true, 3), (27, true, 2), (28, true, 2), (30, true, 7), (31, true, 3), (32, true, 2), (33, true, 7), (35, true, 3), (36, true, 5), (37, true, 2), (38, true, 2), (39, true, 11), (41, true, 9), (45, true, 6), (46, true, 6), (47, true, 6), (49, true, 6), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 6), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 3), (61, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (67, true, 4), (68, false, 24), (69, true, 2), (70, true, 8), (71, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse74_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf149 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse74)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (5, true, 1), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 1), (14, true, 2), (16, true, 1), (17, true, 1), (18, true, 1), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 1), (27, true, 2), (29, true, 3), (31, true, 1), (33, true, 2), (34, true, 1), (37, true, 2), (39, true, 4), (40, true, 4), (42, true, 1), (43, true, 2), (44, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (54, true, 2), (56, true, 2), (58, true, 1), (59, true, 2), (60, true, 2), (63, true, 2), (64, true, 2), (66, true, 2), (67, true, 4), (68, false, 2), (69, true, 2), (70, true, 3), (72, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse74_subset r hr

end ProofLab.Erdos1011N41
