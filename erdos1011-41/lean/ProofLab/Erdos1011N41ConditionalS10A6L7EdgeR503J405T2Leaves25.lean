import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Sparse25
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse25)
    (cert := [(1, true, 10), (2, true, 10), (4, true, 10), (6, true, 10), (9, true, 5), (10, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 10), (22, true, 50), (23, true, 5), (24, true, 6), (25, true, 6), (26, true, 3), (28, true, 5), (29, true, 5), (30, true, 10), (31, true, 5), (32, true, 5), (33, true, 5), (35, true, 10), (36, true, 5), (37, true, 6), (38, true, 3), (39, true, 6), (40, true, 1), (41, true, 11), (42, true, 10), (45, true, 10), (47, true, 10), (49, true, 10), (50, true, 10), (52, true, 10), (53, true, 20), (55, true, 5), (56, true, 5), (58, true, 5), (60, true, 5), (61, true, 10), (63, true, 10), (65, true, 10), (66, true, 10), (72, true, 15), (75, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse25_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse25)
    (cert := [(0, true, 10), (3, true, 5), (4, true, 5), (5, true, 10), (6, true, 5), (7, true, 5), (8, true, 5), (9, true, 10), (10, true, 10), (11, true, 5), (12, true, 10), (13, true, 5), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 10), (23, true, 5), (24, true, 6), (25, true, 6), (26, true, 3), (27, true, 50), (28, true, 5), (30, true, 10), (31, true, 6), (32, true, 3), (33, true, 6), (34, true, 1), (35, true, 11), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 5), (41, true, 10), (43, true, 10), (44, true, 5), (46, true, 10), (47, true, 10), (48, true, 10), (51, true, 10), (52, true, 10), (54, true, 20), (55, true, 5), (57, true, 5), (59, true, 5), (60, true, 5), (61, true, 5), (62, true, 10), (64, true, 5), (66, true, 10), (72, true, 10), (74, true, 5), (76, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse25_subset r hr

end ProofLab.Erdos1011N41
