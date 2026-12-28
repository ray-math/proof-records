import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse18
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse18)
    (cert := [(0, true, 24), (1, true, 4), (2, true, 4), (3, true, 16), (5, true, 4), (6, true, 4), (7, true, 24), (8, true, 4), (9, true, 24), (10, true, 16), (11, true, 24), (13, true, 8), (14, true, 8), (16, true, 8), (17, true, 12), (18, true, 24), (19, true, 20), (21, true, 12), (22, true, 12), (23, true, 24), (25, true, 24), (31, true, 24), (34, true, 24), (48, true, 14), (54, true, 4), (63, true, 4), (64, true, 4), (65, true, 3), (66, true, 6), (67, true, 20), (68, true, 24), (69, true, 24), (70, true, 16), (71, true, 24), (72, true, 24), (73, true, 24), (74, true, 24), (78, true, 10), (79, true, 24), (81, true, 24), (82, true, 16), (83, true, 4), (84, true, 24), (85, false, 20), (86, true, 24)])
    (bcert := [(102, false, 4), (108, false, 4), (132, false, 4), (164, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse18)
    (cert := [(0, true, 94), (3, true, 98), (4, true, 32), (6, true, 66), (7, true, 86), (10, true, 98), (11, true, 98), (12, true, 70), (15, true, 4), (18, true, 82), (20, true, 86), (21, true, 82), (23, true, 82), (24, true, 16), (25, true, 82), (26, true, 16), (27, true, 12), (28, true, 10), (29, true, 6), (30, true, 16), (31, true, 98), (32, true, 4), (33, true, 12), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 12), (39, true, 12), (40, true, 12), (41, true, 12), (42, true, 12), (43, true, 12), (44, true, 16), (45, true, 6), (46, true, 6), (47, true, 12), (49, true, 74), (50, true, 12), (51, true, 16), (52, true, 12), (53, true, 12), (54, true, 16), (55, true, 12), (56, true, 10), (57, true, 6), (58, true, 12), (59, true, 12), (60, true, 12), (61, true, 12), (62, true, 12), (65, true, 37), (66, true, 82), (67, true, 82), (68, true, 94), (69, true, 86), (70, true, 24), (71, true, 98), (72, true, 86), (73, true, 86), (74, true, 82), (75, true, 12), (76, true, 4), (77, true, 8), (79, true, 82), (81, true, 98), (82, true, 82), (83, true, 82), (84, true, 82), (85, true, 86)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
