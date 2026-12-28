import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Sparse71
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf142 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse71)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 80), (8, true, 45), (9, true, 45), (10, true, 45), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 410), (23, true, 45), (24, true, 70), (25, true, 54), (26, true, 81), (27, true, 10), (28, true, 45), (29, true, 54), (30, true, 53), (31, true, 28), (32, true, 89), (34, true, 99), (35, true, 54), (36, true, 26), (37, true, 225), (39, true, 35), (40, true, 170), (42, true, 90), (43, true, 90), (45, true, 90), (47, true, 90), (49, true, 10), (50, true, 60), (51, true, 10), (52, true, 10), (53, true, 90), (56, true, 80), (57, true, 10), (58, true, 45), (59, true, 20), (60, false, 410), (61, false, 70), (62, true, 10), (63, false, 270)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse71_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf143 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse71)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (7, true, 80), (8, true, 45), (9, true, 45), (10, true, 45), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 130), (23, true, 45), (24, true, 350), (26, true, 135), (27, true, 10), (28, true, 45), (29, true, 34), (30, true, 79), (31, true, 22), (32, true, 69), (33, true, 34), (34, true, 79), (35, true, 34), (36, true, 12), (38, true, 145), (39, true, 135), (41, true, 90), (44, true, 90), (46, true, 90), (48, true, 90), (49, true, 10), (50, true, 70), (51, true, 10), (53, true, 70), (54, true, 10), (55, true, 10), (56, true, 90), (58, true, 45), (59, true, 20), (60, false, 130), (61, false, 350), (62, true, 10), (63, true, 100), (64, false, 270)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse71_subset r hr

end ProofLab.Erdos1011N41
