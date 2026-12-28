import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Sparse48
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf96 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse48)
    (cert := [(0, true, 84), (2, true, 36), (3, true, 42), (4, true, 78), (6, true, 52), (10, true, 120), (11, true, 26), (15, true, 78), (16, true, 120), (17, true, 120), (18, true, 120), (19, true, 52), (20, true, 52), (21, true, 26), (22, true, 52), (23, true, 26), (24, true, 42), (25, true, 42), (26, true, 42), (27, true, 42), (28, true, 6), (29, true, 36), (30, true, 42), (31, true, 42), (32, true, 12), (33, true, 30), (34, true, 12), (35, true, 30), (36, true, 78), (37, true, 78), (38, true, 78), (39, true, 42), (40, true, 36), (41, true, 6), (42, true, 6), (43, true, 36), (44, true, 18), (45, true, 24), (46, true, 120), (47, true, 52), (48, true, 120), (49, true, 48), (50, true, 32), (51, true, 50), (52, true, 42), (53, true, 52), (54, true, 26), (55, true, 74), (56, true, 34), (57, true, 22), (58, true, 6), (59, true, 100), (61, true, 10), (62, true, 854), (65, true, 68), (67, true, 172), (69, true, 146), (70, true, 42), (71, true, 42), (72, true, 42), (73, true, 42), (74, true, 42), (75, true, 42), (76, true, 42), (77, true, 42), (78, true, 42), (80, true, 78), (81, true, 42), (82, true, 42), (83, true, 42), (84, true, 42), (85, true, 13), (86, true, 26), (88, true, 120), (89, true, 120), (90, true, 120), (91, true, 120), (92, true, 120), (93, true, 120), (94, true, 78), (95, true, 42), (96, true, 234), (99, true, 120), (101, true, 120), (102, true, 42), (103, false, 906)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse48_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf97 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse48)
    (cert := [(1, true, 2), (2, true, 2), (5, true, 1), (6, true, 2), (7, true, 1), (8, true, 2), (9, true, 2), (10, true, 1), (12, true, 2), (13, true, 1), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 1), (20, true, 1), (22, true, 1), (36, true, 2), (37, true, 2), (38, true, 2), (46, true, 2), (47, true, 3), (50, true, 3), (52, true, 2), (53, true, 1), (56, true, 2), (57, true, 1), (60, true, 2), (63, true, 6), (64, true, 6), (66, true, 1), (67, true, 2), (68, true, 2), (79, true, 2), (86, true, 1), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (93, true, 2), (94, true, 2), (96, true, 6), (98, true, 2), (99, true, 2), (102, true, 2), (103, true, 5), (104, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse48_subset r hr

end ProofLab.Erdos1011N41
