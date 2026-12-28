import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Sparse47
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf94 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse47)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (7, true, 10), (8, true, 10), (10, true, 10), (11, true, 10), (12, true, 5), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 10), (21, true, 5), (22, true, 10), (23, true, 5), (24, true, 50), (26, true, 6), (27, true, 6), (28, true, 3), (30, true, 5), (31, true, 6), (32, true, 3), (33, true, 6), (34, true, 1), (35, true, 11), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 5), (41, true, 10), (42, true, 10), (44, true, 10), (47, true, 10), (49, true, 10), (50, true, 10), (51, true, 10), (53, true, 20), (55, true, 5), (56, true, 5), (58, true, 5), (59, true, 5), (60, true, 10), (62, true, 10), (63, true, 10), (64, true, 10), (65, true, 5), (68, true, 10), (70, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse47_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf95 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse47)
    (cert := [(0, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 5), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 10), (20, true, 5), (23, true, 5), (25, true, 10), (26, true, 6), (27, true, 6), (28, true, 3), (29, true, 50), (30, true, 5), (31, true, 5), (32, true, 5), (33, true, 5), (35, true, 10), (36, true, 5), (37, true, 6), (38, true, 3), (39, true, 6), (40, true, 1), (41, true, 11), (43, true, 10), (45, true, 10), (46, true, 10), (48, true, 10), (50, true, 10), (52, true, 10), (54, true, 20), (55, true, 5), (56, true, 5), (57, true, 5), (59, true, 5), (61, true, 10), (62, true, 10), (64, true, 10), (65, true, 5), (70, true, 10), (71, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse47_subset r hr

end ProofLab.Erdos1011N41
