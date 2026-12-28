import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse4
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse4)
    (cert := [(0, true, 68), (2, true, 52), (5, true, 36), (6, true, 68), (7, true, 16), (8, true, 44), (10, true, 20), (11, true, 20), (15, true, 52), (16, true, 44), (17, true, 16), (18, true, 80), (19, true, 176), (20, true, 16), (21, true, 172), (22, true, 32), (23, true, 24), (24, true, 24), (25, true, 36), (26, true, 16), (27, true, 24), (28, true, 28), (29, true, 16), (30, true, 192), (31, true, 24), (32, true, 12), (33, true, 4), (34, true, 4), (35, true, 32), (36, true, 4), (37, true, 4), (38, true, 20), (39, true, 16), (40, true, 8), (41, true, 32), (42, true, 12), (43, true, 24), (44, true, 24), (45, true, 16), (46, true, 4), (47, true, 16), (48, true, 4), (49, true, 18), (50, true, 4), (51, true, 4), (52, true, 36), (53, true, 4), (54, true, 4), (55, true, 24), (56, true, 24), (57, true, 36), (58, true, 16), (59, true, 24), (60, true, 28), (61, true, 16), (62, true, 9), (63, true, 50), (64, true, 68), (65, true, 64), (66, true, 68), (67, true, 64), (68, true, 68), (69, true, 64), (70, true, 64), (71, true, 20), (72, true, 12), (73, true, 20), (74, true, 4), (75, true, 12), (76, true, 2), (77, false, 172), (78, false, 80), (79, true, 24), (80, true, 52), (81, true, 44), (82, false, 176), (83, false, 192), (84, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse4)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (31, true, 2), (49, true, 2), (62, true, 1), (65, true, 2), (66, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (84, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
