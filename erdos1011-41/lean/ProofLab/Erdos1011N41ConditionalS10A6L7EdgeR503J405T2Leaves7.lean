import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Sparse7
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse7)
    (cert := [(1, true, 1), (4, true, 1), (5, true, 1), (8, true, 1), (10, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (22, true, 1), (31, true, 1), (32, true, 1), (38, true, 1), (39, true, 12), (41, true, 2), (42, true, 1), (44, true, 1), (47, true, 3), (50, true, 1), (51, true, 1), (53, true, 1), (57, true, 1), (58, true, 2), (59, true, 2), (60, true, 3), (61, true, 1), (62, true, 2), (67, true, 2), (72, true, 2), (73, true, 1), (74, true, 1), (75, true, 1), (76, true, 1), (77, true, 2), (79, true, 4), (82, true, 1), (85, true, 1), (87, true, 1), (88, true, 1), (90, true, 1), (93, true, 1), (95, true, 1), (96, true, 1), (97, true, 1), (107, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse7)
    (cert := [(0, true, 22), (2, true, 4), (3, true, 13), (6, true, 18), (7, true, 22), (8, true, 92), (9, true, 9), (10, true, 18), (11, true, 22), (12, true, 18), (13, true, 18), (15, true, 22), (16, true, 22), (17, true, 22), (18, true, 9), (19, true, 9), (20, true, 2), (21, true, 2), (22, true, 9), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 4), (33, true, 4), (34, true, 2), (35, true, 2), (36, true, 4), (37, true, 4), (38, true, 9), (40, true, 170), (42, true, 9), (43, true, 18), (44, true, 9), (45, true, 4), (46, true, 74), (48, true, 31), (49, true, 4), (52, true, 22), (53, true, 9), (54, true, 4), (55, true, 69), (56, true, 74), (57, true, 13), (58, true, 14), (60, true, 18), (63, true, 4), (64, true, 4), (65, true, 4), (66, true, 4), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 4), (78, true, 18), (80, true, 2), (81, true, 2), (83, true, 4), (84, true, 4), (86, true, 4), (89, true, 9), (90, true, 22), (91, true, 22), (92, true, 22), (93, true, 22), (94, true, 22), (95, true, 22), (96, true, 22), (97, true, 18), (98, true, 4), (104, false, 74), (105, true, 73), (106, false, 74), (107, true, 170)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse7_subset r hr

end ProofLab.Erdos1011N41
