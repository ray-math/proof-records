import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Sparse73
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf146 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse73)
    (cert := [(0, true, 10), (1, true, 10), (4, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 5), (29, true, 6), (30, true, 6), (31, true, 3), (32, true, 10), (33, true, 5), (34, true, 5), (35, true, 5), (36, true, 5), (38, true, 10), (41, true, 5), (42, true, 6), (43, true, 3), (44, true, 6), (45, true, 1), (46, true, 11), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 10), (55, true, 10), (58, true, 10), (59, true, 5), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 10), (66, false, 10), (68, true, 10), (72, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse73_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf147 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse73)
    (cert := [(0, true, 5), (2, true, 5), (3, true, 5), (5, true, 5), (6, true, 5), (8, true, 5), (9, true, 5), (11, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 5), (26, true, 35), (27, true, 5), (28, true, 5), (29, true, 6), (30, true, 1), (31, true, 8), (33, true, 5), (34, true, 6), (35, true, 3), (36, true, 6), (37, true, 6), (38, true, 11), (39, true, 5), (40, true, 25), (44, true, 15), (47, true, 10), (48, true, 10), (50, true, 10), (51, true, 10), (52, true, 5), (53, true, 5), (54, true, 10), (56, true, 5), (57, true, 5), (59, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (64, true, 5), (65, true, 10), (66, false, 35), (67, true, 5), (68, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse73_subset r hr

end ProofLab.Erdos1011N41
