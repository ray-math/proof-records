import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Sparse31
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf62 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse31)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (7, true, 10), (8, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 10), (20, true, 10), (21, true, 5), (22, true, 55), (23, true, 6), (24, true, 6), (25, true, 3), (27, true, 5), (28, true, 6), (29, true, 3), (30, true, 6), (31, true, 1), (32, true, 11), (33, true, 5), (34, true, 5), (35, true, 5), (36, true, 5), (38, true, 10), (39, true, 10), (41, true, 10), (43, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (49, true, 20), (51, true, 5), (52, true, 5), (53, true, 5), (55, true, 5), (56, true, 10), (58, true, 10), (59, true, 10), (60, true, 10), (65, true, 10), (66, false, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse31_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf63 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse31)
    (cert := [(0, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 10), (20, true, 10), (21, true, 5), (23, true, 6), (24, true, 6), (25, true, 3), (26, true, 55), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 5), (32, true, 10), (33, true, 5), (34, true, 6), (35, true, 3), (36, true, 6), (37, true, 1), (38, true, 11), (40, true, 10), (42, true, 10), (43, true, 10), (44, true, 10), (46, true, 10), (48, true, 10), (50, true, 20), (51, true, 5), (52, true, 5), (54, true, 5), (55, true, 5), (57, true, 10), (58, true, 10), (60, true, 10), (65, true, 10), (67, false, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse31_subset r hr

end ProofLab.Erdos1011N41
