import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Sparse8
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse8)
    (cert := [(1, true, 20), (2, true, 20), (4, true, 20), (6, true, 20), (9, true, 20), (10, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 25), (16, true, 20), (17, true, 20), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 20), (22, true, 5), (23, true, 100), (24, true, 10), (25, true, 12), (26, true, 12), (27, true, 6), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (34, true, 20), (35, true, 10), (36, true, 20), (37, true, 12), (38, true, 6), (39, true, 12), (40, true, 2), (41, true, 22), (42, true, 20), (44, true, 20), (46, true, 20), (48, true, 20), (49, true, 20), (51, true, 20), (52, true, 40), (54, true, 10), (55, true, 10), (58, true, 5), (59, true, 5), (60, true, 10), (61, true, 20), (63, true, 20), (65, true, 20), (66, true, 20), (68, false, 5), (74, true, 20), (75, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse8_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse8)
    (cert := [(0, true, 10), (3, true, 5), (4, true, 5), (5, true, 10), (6, true, 5), (7, true, 5), (8, true, 5), (9, true, 10), (10, true, 10), (11, true, 5), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 10), (24, true, 5), (25, true, 6), (26, true, 6), (27, true, 3), (28, true, 55), (29, true, 5), (30, true, 6), (31, true, 3), (32, true, 6), (33, true, 1), (34, true, 11), (35, true, 5), (36, true, 10), (37, true, 5), (38, true, 5), (39, true, 5), (41, true, 10), (43, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (50, true, 10), (51, true, 10), (53, true, 20), (54, true, 5), (56, true, 5), (57, true, 5), (60, true, 5), (61, true, 5), (62, true, 10), (64, true, 5), (66, true, 10), (74, true, 10), (76, false, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse8_subset r hr

end ProofLab.Erdos1011N41
