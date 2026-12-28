import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Sparse46
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf92 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse46)
    (cert := [(0, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (26, true, 2), (27, true, 22), (28, true, 2), (30, true, 4), (31, true, 2), (33, true, 2), (37, true, 6), (38, true, 1), (39, true, 3), (40, true, 1), (42, true, 1), (43, true, 2), (45, true, 3), (47, true, 3), (48, true, 3), (49, true, 5), (50, true, 2), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 2), (56, true, 2), (57, true, 4), (58, true, 2), (59, true, 2), (64, true, 8), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (87, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse46_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf93 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse46)
    (cert := [(1, true, 4), (3, true, 2), (4, true, 2), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 2), (12, true, 4), (14, true, 50), (18, true, 27), (19, true, 27), (20, true, 15), (21, true, 15), (22, true, 27), (25, true, 4), (26, true, 4), (28, true, 27), (29, true, 347), (32, true, 81), (33, true, 27), (34, true, 15), (35, true, 15), (36, true, 4), (37, true, 85), (38, true, 4), (41, true, 58), (43, true, 27), (44, true, 19), (46, true, 100), (48, true, 4), (51, true, 58), (60, true, 4), (61, true, 4), (62, true, 2), (63, true, 2), (64, true, 4), (65, true, 4), (66, true, 4), (67, true, 4), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 4), (72, true, 2), (73, true, 4), (74, true, 4), (79, true, 27), (83, true, 4), (84, true, 8), (88, false, 347)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse46_subset r hr

end ProofLab.Erdos1011N41
