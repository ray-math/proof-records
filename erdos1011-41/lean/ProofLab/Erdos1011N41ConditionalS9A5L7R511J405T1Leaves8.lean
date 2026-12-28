import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse8
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse8)
    (cert := [(0, true, 32), (1, true, 2), (2, true, 8), (3, true, 23), (4, true, 8), (5, true, 12), (6, true, 9), (7, true, 20), (8, true, 5), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 4), (13, true, 8), (14, true, 11), (15, true, 1), (16, true, 31), (17, true, 8), (18, true, 12), (19, true, 19), (20, true, 4), (21, true, 8), (23, true, 182), (24, true, 12), (25, true, 12), (26, true, 12), (27, true, 12), (28, true, 12), (29, true, 24), (30, true, 12), (33, true, 82), (34, true, 133), (36, true, 1), (37, true, 11), (38, true, 1), (39, true, 23), (40, true, 1), (41, true, 1), (42, true, 12), (46, true, 13), (47, true, 23), (48, true, 11), (50, true, 11), (52, true, 11), (54, true, 12), (55, true, 11), (56, true, 8), (57, true, 11), (58, true, 12), (59, true, 23), (60, true, 12), (61, true, 16), (62, true, 23), (64, true, 24), (67, true, 23), (69, true, 11), (70, true, 11), (71, true, 4), (72, true, 4), (74, true, 31), (75, true, 12), (76, true, 31), (77, true, 20), (78, true, 31), (79, true, 21), (80, true, 32), (81, true, 21), (82, true, 8), (83, true, 12), (84, true, 1), (86, true, 11), (87, false, 182), (88, true, 19), (89, true, 23), (90, false, 82), (91, false, 133)])
    (bcert := [(102, false, 4), (108, false, 4), (132, false, 4), (164, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse8)
    (cert := [(0, true, 55), (1, true, 8), (2, true, 26), (3, true, 29), (4, true, 26), (5, true, 18), (6, true, 26), (7, true, 33), (8, true, 7), (9, true, 18), (10, true, 18), (11, true, 18), (13, true, 19), (14, true, 19), (15, true, 8), (16, true, 55), (17, true, 18), (18, true, 27), (19, true, 33), (20, true, 7), (22, true, 3), (23, true, 235), (24, true, 7), (25, true, 22), (26, true, 7), (27, true, 7), (28, true, 19), (29, true, 26), (30, true, 22), (31, true, 3), (32, true, 3), (33, true, 101), (35, true, 26), (37, true, 10), (39, true, 29), (43, true, 19), (44, true, 12), (45, true, 7), (47, true, 29), (49, true, 10), (50, true, 10), (51, true, 7), (53, true, 7), (55, true, 10), (56, true, 26), (57, true, 7), (58, true, 7), (59, true, 29), (60, true, 7), (61, true, 16), (63, true, 26), (65, true, 26), (66, true, 29), (68, true, 10), (70, true, 10), (71, true, 9), (72, true, 9), (73, true, 4), (74, true, 55), (75, true, 22), (76, true, 55), (77, true, 48), (78, true, 55), (79, true, 48), (80, true, 55), (81, true, 48), (82, true, 26), (83, true, 19), (85, true, 3), (86, true, 7), (87, false, 235), (88, true, 33), (89, true, 37), (90, false, 101), (91, true, 26)])
    (bcert := [(102, false, 9), (108, false, 9), (132, false, 9), (164, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
