import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse6
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse6)
    (cert := [(0, true, 12), (1, true, 18), (2, true, 6), (3, true, 12), (4, true, 18), (6, true, 18), (7, true, 16), (8, true, 16), (9, true, 10), (12, true, 6), (16, true, 10), (18, true, 16), (19, true, 10), (21, true, 2), (22, true, 12), (23, true, 14), (25, true, 6), (26, true, 48), (27, true, 6), (29, true, 6), (32, true, 6), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 10), (39, true, 10), (40, true, 6), (41, true, 6), (43, true, 2), (44, true, 4), (46, true, 4), (47, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 6), (54, true, 10), (56, true, 6), (58, true, 6), (61, true, 6), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (69, true, 5), (70, true, 2), (71, true, 12), (72, true, 12), (73, true, 18), (74, true, 18), (75, true, 18), (76, true, 18), (77, true, 18), (78, true, 10), (79, true, 2), (81, true, 6), (83, false, 48), (84, false, 12), (85, true, 10), (86, true, 10), (87, true, 10), (88, false, 14), (89, true, 10), (90, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse6)
    (cert := [(0, true, 80), (1, true, 72), (2, true, 40), (4, true, 80), (5, true, 60), (6, true, 52), (7, true, 60), (8, true, 60), (9, true, 40), (10, true, 8), (11, true, 8), (13, true, 8), (14, true, 20), (15, true, 12), (16, true, 80), (17, true, 24), (19, true, 68), (20, true, 12), (22, true, 40), (24, true, 60), (26, true, 64), (28, true, 20), (30, true, 20), (31, true, 20), (33, true, 20), (39, true, 60), (42, true, 20), (45, true, 20), (46, true, 20), (48, true, 20), (55, true, 50), (57, true, 20), (58, true, 4), (59, true, 20), (60, true, 20), (62, true, 20), (67, true, 4), (68, true, 4), (69, true, 21), (70, true, 80), (71, true, 80), (72, true, 80), (73, true, 80), (74, true, 30), (75, true, 80), (76, true, 80), (77, true, 80), (78, true, 60), (80, true, 20), (82, true, 10), (83, false, 64), (84, false, 40), (85, true, 60), (86, true, 72), (87, true, 60), (88, true, 60), (89, false, 24)])
    (bcert := [(102, false, 4), (108, false, 4), (132, false, 4), (164, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
