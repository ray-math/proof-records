import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse11
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse11)
    (cert := [(0, true, 4), (2, true, 2), (4, true, 2), (5, true, 4), (6, true, 2), (8, true, 2), (9, true, 4), (10, true, 2), (11, true, 2), (12, true, 2), (16, true, 2), (17, true, 2), (23, true, 16), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 10), (30, true, 2), (31, true, 2), (32, true, 6), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (49, true, 1), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 2), (59, true, 2), (61, true, 2), (62, false, 16), (63, false, 10), (64, false, 6), (66, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse11)
    (cert := [(0, true, 33), (1, true, 1), (2, true, 6), (3, true, 23), (4, true, 1), (6, true, 27), (7, true, 7), (8, true, 11), (9, true, 29), (11, true, 11), (13, true, 4), (14, true, 4), (15, true, 4), (18, true, 6), (19, true, 4), (20, true, 40), (21, true, 4), (22, true, 6), (23, true, 153), (24, true, 11), (25, true, 22), (26, true, 11), (27, true, 22), (28, true, 22), (29, true, 67), (30, true, 22), (31, true, 22), (32, true, 87), (33, true, 22), (34, true, 22), (35, true, 22), (36, true, 11), (37, true, 11), (38, true, 22), (39, true, 22), (40, true, 6), (41, true, 22), (42, true, 1), (43, true, 1), (44, true, 22), (45, true, 22), (46, true, 22), (47, true, 2), (48, true, 2), (49, true, 1), (50, true, 33), (51, true, 33), (52, true, 33), (53, true, 33), (54, true, 33), (55, true, 33), (56, true, 33), (57, true, 33), (58, true, 11), (59, true, 22), (60, true, 5), (61, true, 11), (62, false, 153), (63, false, 67), (64, false, 87), (65, true, 11), (66, false, 40)])
    (bcert := [(102, false, 2), (108, false, 2), (132, false, 2), (164, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
