import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse9
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse9)
    (cert := [(0, true, 80), (1, true, 28), (2, true, 40), (4, true, 40), (5, true, 60), (6, true, 28), (7, true, 60), (8, true, 60), (9, true, 40), (10, true, 32), (11, true, 32), (13, true, 32), (14, true, 20), (15, true, 20), (16, true, 28), (17, true, 80), (18, true, 36), (20, true, 32), (21, true, 48), (22, true, 60), (24, true, 116), (26, true, 20), (28, true, 20), (29, true, 4), (30, true, 16), (32, true, 4), (33, true, 16), (34, true, 60), (37, true, 20), (39, true, 20), (40, true, 20), (43, true, 20), (45, true, 50), (47, true, 20), (48, true, 16), (50, true, 20), (52, true, 16), (53, true, 4), (55, true, 20), (56, true, 16), (58, true, 16), (59, true, 9), (60, true, 80), (61, true, 30), (62, true, 80), (63, true, 80), (64, true, 80), (65, true, 80), (66, true, 80), (67, true, 80), (68, true, 60), (69, true, 20), (71, true, 10), (73, false, 116), (74, true, 60), (75, true, 48), (76, true, 60), (77, false, 36)])
    (bcert := [(102, false, 16), (108, false, 16), (132, false, 16), (164, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse9)
    (cert := [(0, true, 15), (1, true, 13), (2, true, 7), (3, true, 1), (4, true, 12), (6, true, 10), (7, true, 16), (8, true, 16), (9, true, 9), (10, true, 6), (11, true, 6), (12, true, 4), (13, true, 6), (14, true, 3), (16, true, 9), (17, true, 15), (19, true, 16), (20, true, 6), (21, true, 9), (22, true, 12), (23, true, 4), (24, true, 59), (25, true, 4), (26, true, 3), (27, true, 4), (28, true, 3), (31, true, 7), (33, true, 3), (34, true, 12), (35, true, 4), (36, true, 4), (37, true, 3), (38, true, 4), (39, true, 3), (40, true, 4), (41, true, 1), (42, true, 2), (43, true, 3), (44, true, 4), (45, true, 10), (46, true, 4), (47, true, 3), (49, true, 7), (51, true, 3), (54, true, 7), (55, true, 3), (57, true, 3), (58, true, 3), (59, true, 2), (60, true, 15), (61, true, 5), (62, true, 15), (63, true, 19), (64, true, 19), (65, true, 19), (66, true, 19), (67, true, 19), (68, true, 12), (69, true, 3), (70, true, 4), (72, true, 2), (73, false, 59), (74, true, 12), (75, true, 9), (76, true, 12), (77, true, 16)])
    (bcert := [(102, false, 3), (108, false, 3), (132, false, 3), (164, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
