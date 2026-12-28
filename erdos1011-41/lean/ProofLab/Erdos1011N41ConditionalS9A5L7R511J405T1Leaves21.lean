import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse21
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse21)
    (cert := [(0, true, 16), (1, true, 6), (2, true, 8), (3, true, 12), (4, true, 16), (5, true, 8), (6, true, 12), (7, true, 12), (8, true, 8), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 6), (13, true, 6), (15, true, 4), (16, true, 12), (17, true, 6), (18, true, 12), (19, true, 4), (20, true, 12), (21, true, 10), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 12), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 10), (34, true, 2), (36, true, 4), (37, true, 4), (38, true, 4), (39, true, 4), (41, true, 2), (42, true, 2), (43, true, 3), (44, true, 8), (45, true, 16), (46, true, 16), (47, true, 16), (48, true, 16), (49, true, 16), (50, true, 6), (51, true, 16), (52, true, 12), (53, true, 4), (55, true, 2), (56, true, 12), (57, true, 12), (58, true, 2), (59, true, 8), (60, false, 4), (61, false, 4), (62, false, 10), (63, true, 12), (64, true, 4)])
    (bcert := [(102, false, 2), (108, false, 2), (132, false, 2), (164, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse21)
    (cert := [(0, true, 20), (3, true, 12), (4, true, 20), (5, true, 20), (6, true, 12), (7, true, 20), (8, true, 20), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 12), (13, true, 8), (14, true, 24), (16, true, 20), (17, true, 12), (18, true, 20), (20, true, 20), (22, true, 20), (28, true, 24), (33, true, 10), (35, true, 4), (40, true, 4), (42, true, 4), (43, true, 1), (44, true, 20), (45, true, 20), (46, true, 20), (47, true, 20), (48, true, 20), (49, true, 20), (50, true, 10), (51, true, 20), (52, true, 20), (54, true, 10), (56, true, 20), (57, true, 20), (59, true, 12), (62, true, 20), (63, false, 24), (64, false, 24)])
    (bcert := [(102, false, 4), (108, false, 4), (132, false, 4), (164, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
