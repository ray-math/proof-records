import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse17
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse17)
    (cert := [(0, true, 6), (1, true, 4), (2, true, 6), (3, true, 1), (4, true, 6), (5, true, 4), (6, true, 5), (7, true, 4), (8, true, 3), (12, true, 1), (14, true, 5), (16, true, 5), (18, true, 1), (19, true, 5), (21, true, 4), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 4), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 4), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (42, true, 4), (43, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (54, true, 2), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 2), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 4), (64, true, 1), (65, true, 1), (67, true, 4), (68, false, 5), (69, true, 4), (70, true, 5), (71, true, 5), (73, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse17)
    (cert := [(0, true, 20), (2, true, 12), (4, true, 20), (5, true, 20), (6, true, 12), (7, true, 20), (8, true, 20), (9, true, 8), (10, true, 8), (11, true, 8), (13, true, 12), (14, true, 20), (15, true, 24), (16, true, 8), (17, true, 12), (20, true, 20), (21, true, 20), (26, true, 20), (32, true, 24), (41, true, 10), (44, true, 4), (52, true, 4), (53, true, 4), (54, true, 1), (55, true, 10), (56, true, 20), (57, true, 20), (58, true, 20), (59, true, 20), (60, true, 20), (61, true, 20), (62, true, 20), (63, true, 20), (66, true, 10), (67, true, 20), (69, true, 20), (70, true, 12), (72, true, 20), (73, false, 24), (74, false, 24)])
    (bcert := [(102, false, 4), (108, false, 4), (132, false, 4), (164, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
