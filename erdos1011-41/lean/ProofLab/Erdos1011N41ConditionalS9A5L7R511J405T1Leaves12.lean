import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse12
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse12)
    (cert := [(0, true, 20), (1, true, 1), (2, true, 6), (4, true, 1), (5, true, 9), (6, true, 12), (9, true, 16), (10, true, 11), (11, true, 1), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 6), (16, true, 4), (18, true, 7), (19, true, 4), (20, true, 3), (21, true, 3), (23, true, 91), (24, true, 7), (25, true, 9), (26, true, 4), (27, true, 7), (28, true, 9), (29, true, 9), (30, true, 57), (32, true, 4), (33, true, 13), (34, true, 13), (36, true, 4), (37, true, 51), (40, true, 9), (42, true, 4), (43, true, 9), (45, true, 9), (47, true, 4), (49, true, 7), (50, true, 6), (51, true, 13), (54, true, 4), (55, true, 9), (56, true, 4), (57, true, 4), (59, true, 9), (60, true, 1), (61, true, 1), (62, true, 9), (63, true, 4), (64, true, 13), (66, true, 13), (67, true, 4), (68, true, 2), (69, true, 2), (71, true, 16), (72, true, 20), (73, true, 20), (74, true, 20), (75, true, 20), (76, true, 16), (77, true, 16), (78, true, 20), (79, true, 7), (81, true, 4), (82, true, 9), (84, true, 3), (85, true, 7), (86, false, 91), (87, false, 57), (88, false, 51), (89, true, 7), (90, true, 7)])
    (bcert := [(102, false, 2), (108, false, 2), (132, false, 2), (164, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse12)
    (cert := [(0, true, 12), (2, true, 8), (3, true, 20), (4, true, 8), (6, true, 12), (7, true, 4), (8, true, 4), (9, true, 12), (10, true, 16), (17, true, 28), (22, true, 12), (23, true, 56), (25, true, 4), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 16), (31, true, 4), (33, true, 8), (34, true, 8), (35, true, 4), (38, true, 4), (39, true, 24), (41, true, 4), (44, true, 4), (46, true, 4), (48, true, 4), (49, true, 8), (52, true, 8), (53, true, 4), (55, true, 4), (58, true, 2), (59, true, 4), (62, true, 4), (63, true, 4), (64, true, 8), (65, true, 8), (67, true, 4), (70, true, 1), (71, true, 12), (72, true, 12), (73, true, 12), (74, true, 12), (75, true, 10), (76, true, 12), (77, true, 12), (78, true, 12), (79, true, 4), (80, true, 4), (82, true, 4), (83, true, 2), (85, true, 4), (86, false, 56), (87, false, 16), (88, true, 4), (89, false, 24), (90, false, 16), (91, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
