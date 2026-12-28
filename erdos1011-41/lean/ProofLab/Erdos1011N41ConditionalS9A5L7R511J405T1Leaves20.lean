import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse20
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse20)
    (cert := [(0, true, 8), (3, true, 6), (4, true, 8), (5, true, 8), (6, true, 2), (7, true, 6), (8, true, 8), (13, true, 2), (15, true, 8), (17, true, 4), (19, true, 6), (20, true, 2), (21, true, 20), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 24), (28, true, 6), (30, true, 4), (32, true, 6), (33, true, 6), (34, true, 32), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 6), (42, true, 2), (43, true, 2), (44, true, 6), (47, true, 6), (48, true, 2), (49, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 6), (58, true, 4), (59, true, 6), (62, true, 6), (65, true, 1), (66, true, 6), (67, true, 8), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 8), (72, true, 8), (73, true, 8), (74, true, 2), (75, true, 4), (76, true, 2), (78, true, 2), (79, true, 2), (80, true, 8), (81, true, 4), (82, false, 20), (83, false, 12), (84, false, 24), (85, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse20)
    (cert := [(0, true, 16), (1, true, 6), (2, true, 8), (3, true, 12), (5, true, 16), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 8), (10, true, 4), (11, true, 4), (12, true, 4), (14, true, 6), (15, true, 6), (16, true, 4), (17, true, 12), (18, true, 6), (20, true, 12), (21, true, 4), (23, true, 12), (27, true, 10), (28, true, 4), (29, true, 4), (31, true, 4), (33, true, 4), (35, true, 12), (41, true, 4), (42, true, 4), (45, true, 4), (46, true, 4), (50, true, 10), (51, true, 2), (56, true, 4), (57, true, 4), (60, true, 4), (61, true, 4), (63, true, 2), (64, true, 2), (65, true, 3), (66, true, 8), (67, true, 16), (68, true, 16), (69, true, 16), (70, true, 16), (71, true, 16), (72, true, 6), (73, true, 16), (74, true, 12), (75, true, 4), (77, true, 2), (78, true, 12), (79, true, 12), (80, true, 2), (81, true, 8), (82, false, 4), (83, false, 4), (84, false, 10), (85, true, 12), (86, false, 4)])
    (bcert := [(102, false, 2), (108, false, 2), (132, false, 2), (164, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
