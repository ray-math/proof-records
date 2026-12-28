import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse14
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse14)
    (cert := [(0, true, 212), (1, true, 72), (4, true, 120), (6, true, 148), (7, true, 204), (8, true, 12), (9, true, 48), (10, true, 48), (11, true, 48), (12, true, 8), (14, true, 64), (15, true, 8), (16, true, 48), (17, true, 112), (18, true, 48), (20, true, 72), (21, true, 204), (22, true, 164), (23, true, 756), (24, true, 92), (25, true, 112), (26, true, 100), (27, true, 8), (28, true, 4), (30, true, 4), (31, true, 100), (32, true, 196), (33, true, 92), (34, true, 92), (35, true, 112), (36, true, 396), (38, true, 92), (40, true, 100), (41, true, 8), (43, true, 8), (45, true, 100), (47, true, 92), (48, true, 92), (49, true, 92), (51, true, 62), (52, true, 100), (53, true, 12), (54, true, 12), (56, true, 8), (58, true, 8), (60, true, 100), (61, true, 92), (62, true, 92), (63, true, 24), (64, true, 24), (65, true, 7), (66, true, 120), (67, true, 212), (68, true, 212), (69, true, 212), (70, true, 150), (71, true, 120), (72, true, 120), (73, true, 212), (74, true, 112), (75, true, 8), (76, true, 92), (77, true, 50), (78, true, 112), (79, false, 756), (80, false, 196), (81, true, 112), (82, false, 396), (83, true, 368), (84, true, 112)])
    (bcert := [(102, false, 24), (108, false, 24), (132, false, 24), (164, false, 24)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse14)
    (cert := [(0, true, 4), (2, true, 2), (3, true, 1), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (16, true, 2), (18, true, 2), (19, true, 1), (20, true, 2), (23, true, 7), (25, true, 2), (26, true, 2), (27, true, 2), (29, true, 2), (31, true, 2), (35, true, 2), (37, true, 2), (39, true, 13), (40, true, 2), (42, true, 2), (44, true, 2), (46, true, 2), (50, true, 2), (52, true, 2), (55, true, 1), (57, true, 2), (59, true, 2), (60, true, 2), (63, true, 1), (64, true, 1), (66, true, 4), (67, true, 4), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 4), (72, true, 4), (73, true, 4), (74, true, 2), (75, true, 2), (78, true, 2), (79, false, 7), (81, true, 2), (82, true, 2), (83, false, 13)])
    (bcert := [(102, false, 1), (108, false, 1), (132, false, 1), (142, false, 1), (164, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
