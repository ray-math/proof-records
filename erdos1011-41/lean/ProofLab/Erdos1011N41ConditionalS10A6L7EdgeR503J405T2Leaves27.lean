import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Sparse27
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf54 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse27)
    (cert := [(0, true, 4), (3, true, 3), (4, true, 2), (6, true, 4), (10, true, 3), (11, true, 4), (13, true, 4), (14, true, 8), (15, true, 4), (16, true, 4), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 4), (21, true, 2), (22, true, 1), (24, true, 3), (25, true, 6), (26, true, 2), (29, true, 1), (30, true, 8), (31, true, 4), (32, true, 1), (33, true, 2), (34, true, 2), (35, true, 1), (36, true, 4), (37, true, 1), (38, true, 3), (41, true, 2), (42, true, 4), (43, true, 5), (44, true, 8), (45, true, 1), (46, true, 4), (47, true, 2), (48, true, 1), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 8), (53, true, 8), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 2), (59, false, 4), (64, true, 12), (65, true, 5), (66, true, 9), (67, true, 2), (68, true, 6), (69, true, 9), (70, false, 2), (71, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse27_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf55 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse27)
    (cert := [(0, true, 10), (1, true, 2), (2, true, 2), (3, true, 5), (5, true, 2), (6, true, 10), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 7), (11, true, 10), (12, true, 2), (13, true, 10), (14, true, 20), (15, true, 10), (16, true, 10), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 10), (21, true, 4), (22, true, 3), (23, true, 1), (24, true, 8), (27, true, 10), (28, true, 10), (29, true, 3), (30, true, 20), (31, true, 10), (32, true, 2), (33, true, 7), (34, true, 6), (35, true, 3), (36, true, 4), (37, true, 3), (38, true, 5), (39, true, 4), (40, true, 6), (42, true, 10), (43, true, 6), (44, true, 18), (47, true, 6), (48, true, 3), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 18), (53, true, 18), (54, true, 10), (55, true, 10), (56, true, 10), (58, true, 4), (59, false, 10), (64, true, 30), (65, true, 7), (66, true, 18), (67, true, 4), (69, true, 16), (70, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse27_subset r hr

end ProofLab.Erdos1011N41
