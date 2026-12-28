import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse5
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse5)
    (cert := [(0, true, 6), (3, true, 6), (4, true, 2), (5, true, 6), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (14, true, 2), (15, true, 2), (17, true, 6), (19, true, 6), (22, true, 2), (23, true, 2), (24, true, 16), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 4), (33, true, 2), (34, true, 2), (35, true, 24), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 4), (45, true, 2), (46, true, 4), (48, true, 4), (49, true, 4), (50, true, 4), (57, true, 1), (58, true, 6), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 6), (64, true, 4), (65, true, 6), (66, true, 2), (68, true, 4), (69, false, 16), (70, false, 2), (71, true, 2), (72, true, 6), (73, true, 6), (74, false, 2), (75, true, 2), (77, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse5)
    (cert := [(0, true, 16), (1, true, 11), (2, true, 12), (3, true, 14), (5, true, 16), (6, true, 12), (7, true, 14), (8, true, 12), (9, true, 12), (11, true, 2), (12, true, 2), (13, true, 2), (16, true, 3), (17, true, 9), (18, true, 1), (19, true, 12), (20, true, 3), (21, true, 4), (22, true, 4), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 12), (34, true, 12), (36, true, 12), (41, true, 4), (42, true, 4), (43, true, 4), (44, true, 4), (45, true, 12), (47, true, 1), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 1), (56, true, 1), (57, true, 5), (58, true, 4), (59, true, 16), (60, true, 16), (61, true, 16), (62, true, 16), (63, true, 16), (64, true, 4), (65, true, 16), (66, true, 12), (67, true, 4), (70, false, 4), (71, true, 12), (72, true, 7), (73, true, 10), (75, true, 12), (76, false, 1), (77, true, 12)])
    (bcert := [(102, false, 1), (108, false, 1), (132, false, 1), (164, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
