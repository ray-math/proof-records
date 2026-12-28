import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse3
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse3)
    (cert := [(0, true, 12), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 64), (7, true, 2), (8, true, 42), (11, true, 28), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (23, true, 2), (24, true, 10), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 8), (31, true, 2), (32, true, 12), (33, true, 12), (34, true, 2), (36, true, 2), (37, true, 12), (41, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 7), (50, true, 2), (51, false, 28), (53, true, 2), (54, false, 92)])
    (bcert := [(102, false, 14), (108, false, 14), (110, false, 26), (132, false, 14), (134, false, 26), (140, false, 26), (142, false, 42), (164, false, 14), (172, false, 26)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse3)
    (cert := [(0, true, 12), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 54), (9, true, 42), (10, true, 22), (11, true, 16), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 8), (25, true, 2), (26, true, 2), (28, true, 2), (29, true, 10), (30, true, 14), (35, true, 14), (36, true, 2), (38, true, 10), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (49, true, 7), (50, true, 2), (51, false, 16), (52, false, 22), (53, true, 2), (55, false, 82)])
    (bcert := [(102, false, 14), (108, false, 14), (110, false, 26), (132, false, 14), (134, false, 26), (140, false, 26), (142, false, 42), (164, false, 14), (166, false, 26)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
