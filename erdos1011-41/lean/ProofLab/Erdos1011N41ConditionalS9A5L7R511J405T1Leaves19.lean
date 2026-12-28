import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse19
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse19)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 6), (4, true, 6), (5, true, 8), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 62), (12, true, 6), (13, true, 42), (15, true, 6), (16, true, 6), (17, true, 2), (19, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 2), (25, true, 6), (26, true, 6), (27, true, 2), (28, true, 6), (30, true, 4), (31, true, 4), (32, true, 14), (34, true, 6), (35, true, 8), (37, true, 2), (38, true, 6), (39, true, 6), (40, true, 7), (41, true, 6), (42, true, 6), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 6), (49, true, 6), (50, true, 6), (51, true, 6), (52, false, 90)])
    (bcert := [(102, false, 14), (108, false, 14), (110, false, 22), (132, false, 14), (134, false, 22), (140, false, 22), (142, false, 42), (164, false, 14), (172, false, 22)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse19)
    (cert := [(0, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (10, true, 1), (11, true, 8), (14, true, 6), (15, true, 1), (16, true, 1), (18, true, 1), (20, true, 1), (22, true, 1), (23, true, 1), (25, true, 1), (27, true, 1), (29, true, 1), (31, true, 1), (33, true, 2), (34, true, 1), (36, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (53, false, 12)])
    (bcert := [(102, false, 2), (108, false, 2), (110, false, 3), (132, false, 2), (134, false, 3), (140, false, 3), (142, false, 6), (164, false, 2), (166, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
