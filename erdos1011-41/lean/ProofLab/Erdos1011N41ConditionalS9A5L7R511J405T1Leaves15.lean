import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse15
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse15)
    (cert := [(0, true, 42), (1, true, 28), (2, true, 14), (3, true, 30), (4, true, 14), (5, true, 42), (6, true, 32), (7, true, 42), (8, true, 16), (10, true, 24), (11, true, 24), (12, true, 24), (13, true, 4), (14, true, 32), (16, true, 24), (17, true, 24), (18, true, 18), (19, true, 18), (20, true, 14), (22, true, 26), (23, true, 14), (24, true, 14), (25, true, 14), (26, true, 14), (27, true, 42), (28, true, 42), (29, true, 42), (30, true, 14), (31, true, 14), (32, true, 14), (33, true, 14), (36, true, 42), (38, true, 12), (46, true, 14), (47, true, 14), (49, true, 14), (52, true, 14), (54, true, 12), (57, true, 12), (58, true, 9), (59, true, 56), (60, true, 56), (61, true, 56), (62, true, 56), (63, true, 56), (64, true, 56), (65, true, 56), (66, true, 56), (67, true, 12), (68, true, 14), (69, true, 26), (72, true, 42), (73, true, 42), (74, true, 42)])
    (bcert := [(102, false, 12), (108, false, 12), (132, false, 12), (164, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse15)
    (cert := [(4, true, 2), (7, true, 2), (9, true, 4), (10, true, 2), (11, true, 2), (12, true, 2), (15, true, 26), (17, true, 2), (18, true, 18), (21, true, 2), (22, true, 2), (34, true, 2), (35, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 4), (45, true, 2), (48, true, 6), (50, true, 2), (51, true, 4), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 3), (59, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (66, true, 2), (67, true, 2), (69, true, 2), (70, false, 2), (72, false, 38)])
    (bcert := [(102, false, 6), (108, false, 6), (110, false, 10), (132, false, 6), (134, false, 10), (140, false, 10), (142, false, 18), (164, false, 6), (172, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
