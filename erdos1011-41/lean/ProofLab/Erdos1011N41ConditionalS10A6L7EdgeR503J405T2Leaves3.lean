import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Sparse3
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(517, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(517, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse3)
    (cert := [(0, true, 2), (1, true, 1), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 11), (10, true, 1), (12, true, 1), (13, true, 2), (17, true, 12), (18, true, 2), (19, true, 2), (20, true, 1), (21, true, 1), (22, true, 1), (24, true, 2), (25, true, 2), (26, true, 12), (27, true, 12), (28, true, 10), (31, true, 1), (33, true, 3), (35, true, 1), (37, true, 2), (38, true, 1), (40, true, 2), (41, true, 1), (42, true, 4), (43, true, 9), (45, true, 1), (46, true, 14), (47, true, 2), (49, true, 2), (52, true, 2), (54, true, 2), (55, true, 2), (58, true, 2), (59, true, 2), (61, true, 2), (62, true, 2), (64, true, 1), (66, true, 1), (67, true, 1), (69, true, 1), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 10), (74, true, 12), (75, true, 1), (76, true, 2), (77, false, 10), (83, false, 4), (84, false, 9), (85, true, 12), (86, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse3)
    (cert := [(0, true, 9), (2, true, 9), (3, true, 6), (5, true, 3), (6, true, 9), (8, true, 3), (9, true, 9), (11, true, 1), (12, true, 4), (13, true, 9), (14, true, 22), (15, true, 9), (16, true, 5), (17, true, 25), (18, true, 22), (19, true, 9), (20, true, 7), (21, true, 7), (22, true, 7), (23, true, 6), (24, true, 8), (29, true, 16), (30, true, 75), (31, true, 7), (32, true, 2), (33, true, 14), (34, true, 5), (35, true, 7), (36, true, 2), (37, true, 4), (38, true, 15), (39, true, 9), (40, true, 5), (41, true, 7), (42, true, 17), (44, true, 4), (45, true, 2), (46, true, 19), (47, true, 14), (48, true, 14), (50, true, 13), (51, true, 14), (53, true, 14), (55, true, 9), (56, true, 5), (57, true, 14), (59, true, 5), (60, true, 9), (61, true, 28), (63, true, 7), (65, true, 2), (66, true, 5), (68, true, 7), (69, true, 7), (70, true, 9), (71, true, 9), (72, true, 3), (74, true, 9), (75, true, 5), (76, true, 9), (78, false, 16), (83, false, 17), (84, true, 4), (85, false, 13), (86, false, 75)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse3_subset r hr

end ProofLab.Erdos1011N41
