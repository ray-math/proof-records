import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse16
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse16)
    (cert := [(3, true, 2), (6, true, 2), (7, true, 4), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 22), (15, true, 18), (16, true, 6), (19, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 6), (51, true, 6), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 3), (60, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (71, true, 2), (72, false, 6), (75, false, 34)])
    (bcert := [(102, false, 6), (108, false, 6), (110, false, 10), (132, false, 6), (134, false, 10), (140, false, 10), (142, false, 18), (164, false, 6), (166, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse16)
    (cert := [(0, true, 8), (1, true, 4), (2, true, 2), (3, true, 8), (4, true, 2), (5, true, 6), (6, true, 2), (11, true, 2), (12, true, 8), (14, true, 4), (16, true, 38), (17, true, 14), (18, true, 4), (19, true, 2), (20, true, 6), (21, true, 2), (22, true, 2), (23, true, 6), (24, true, 2), (25, true, 4), (26, true, 4), (27, true, 18), (28, true, 4), (29, true, 6), (30, true, 2), (31, true, 2), (32, true, 6), (33, true, 2), (34, true, 2), (35, true, 4), (36, true, 4), (39, true, 2), (40, true, 6), (44, true, 2), (46, true, 2), (48, true, 6), (49, true, 4), (50, true, 4), (59, true, 1), (60, true, 8), (61, true, 8), (62, true, 8), (63, true, 8), (64, true, 6), (65, true, 8), (66, true, 8), (67, true, 8), (68, true, 2), (69, true, 2), (70, true, 4), (71, true, 2), (72, false, 38), (73, true, 2), (74, true, 8), (75, true, 4), (76, false, 14), (77, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
