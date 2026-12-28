import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse7
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse7)
    (cert := [(0, true, 88), (1, true, 96), (2, true, 24), (3, true, 40), (4, true, 12), (5, true, 96), (6, true, 76), (7, true, 76), (8, true, 76), (9, true, 48), (13, true, 8), (15, true, 20), (17, true, 88), (18, true, 76), (19, true, 88), (21, true, 52), (23, true, 68), (24, true, 8), (25, true, 176), (26, true, 8), (27, true, 20), (28, true, 8), (29, true, 20), (30, true, 28), (31, true, 20), (32, true, 68), (33, true, 8), (34, true, 8), (35, true, 20), (36, true, 8), (37, true, 20), (38, true, 16), (39, true, 12), (40, true, 20), (41, true, 8), (47, true, 54), (49, true, 8), (50, true, 20), (52, true, 8), (53, true, 20), (56, true, 28), (57, true, 20), (74, true, 27), (75, true, 88), (76, true, 88), (77, true, 88), (78, true, 96), (79, true, 42), (80, true, 96), (81, true, 96), (82, true, 96), (83, true, 68), (84, true, 20), (85, true, 8), (86, true, 14), (87, false, 176), (88, false, 52), (89, true, 68), (90, true, 88), (91, true, 88), (92, true, 68), (93, true, 76)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse7)
    (cert := [(10, true, 12), (11, true, 2), (12, true, 2), (14, true, 2), (16, true, 60), (19, true, 2), (20, true, 42), (22, true, 2), (25, true, 32), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (51, true, 2), (52, true, 12), (54, true, 2), (55, true, 2), (56, true, 10), (58, true, 12), (59, true, 2), (60, true, 10), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 10), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 7), (83, true, 2), (87, false, 32), (88, true, 2), (89, false, 88)])
    (bcert := [(102, false, 14), (108, false, 14), (110, false, 26), (132, false, 14), (134, false, 26), (140, false, 26), (142, false, 42), (164, false, 14), (172, false, 26)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
