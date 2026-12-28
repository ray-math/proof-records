import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Sparse45
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf90 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse45)
    (cert := [(0, true, 36), (1, true, 2), (7, true, 26), (8, true, 22), (9, true, 26), (11, true, 24), (12, true, 36), (16, true, 12), (17, true, 26), (18, true, 26), (19, true, 26), (20, true, 26), (21, true, 36), (22, true, 26), (23, true, 26), (24, true, 14), (25, true, 14), (26, true, 10), (27, true, 2), (28, true, 14), (29, true, 2), (30, true, 10), (31, true, 10), (32, true, 6), (33, true, 4), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 2), (39, true, 8), (40, true, 6), (41, true, 4), (42, true, 26), (43, true, 2), (44, true, 8), (45, true, 10), (46, true, 10), (48, true, 14), (49, true, 22), (50, true, 18), (51, true, 376), (53, true, 10), (55, true, 2), (56, true, 10), (57, true, 10), (59, true, 40), (60, true, 10), (62, true, 28), (63, true, 14), (64, true, 2), (67, true, 18), (69, true, 22), (70, true, 6), (72, true, 4), (73, true, 18), (74, true, 10), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 10), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (86, true, 10), (87, true, 10), (88, true, 10), (89, true, 10), (90, true, 26), (92, true, 10), (93, true, 10), (94, true, 10), (95, true, 10), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 10), (100, true, 1), (101, true, 12), (102, true, 34), (103, true, 36), (104, true, 36), (105, true, 36), (106, true, 36), (107, true, 36), (108, true, 36), (109, true, 26), (110, true, 10), (111, true, 26), (112, false, 390)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse45_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf91 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse45)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (47, true, 18), (49, true, 4), (52, true, 2), (54, true, 2), (58, true, 4), (61, true, 4), (63, true, 2), (65, true, 2), (66, true, 3), (67, true, 3), (68, true, 1), (69, true, 3), (71, true, 4), (91, true, 2), (100, true, 1), (107, true, 2), (108, true, 2), (113, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse45_subset r hr

end ProofLab.Erdos1011N41
