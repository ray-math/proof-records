import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse24
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse24)
    (cert := [(0, true, 10), (1, true, 2), (2, true, 6), (3, true, 2), (4, true, 10), (5, true, 2), (6, true, 10), (7, true, 6), (8, true, 2), (9, true, 10), (10, true, 2), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 6), (15, true, 10), (16, true, 8), (18, true, 4), (19, true, 6), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 8), (24, true, 6), (25, true, 2), (27, true, 2), (29, true, 2), (30, true, 1), (31, true, 2), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 6), (36, true, 8), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 4), (42, true, 10), (43, true, 10), (44, true, 6), (47, true, 10), (48, true, 8), (49, false, 8)])
    (bcert := [(102, false, 2), (108, false, 2), (132, false, 2), (164, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse24_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse24)
    (cert := [(0, true, 40), (1, true, 4), (2, true, 24), (3, true, 4), (4, true, 40), (5, true, 4), (7, true, 24), (8, true, 4), (9, true, 40), (11, true, 16), (12, true, 16), (13, true, 16), (14, true, 24), (15, true, 40), (17, true, 40), (18, true, 16), (19, true, 24), (20, true, 40), (21, true, 40), (22, true, 40), (23, true, 40), (24, true, 22), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 8), (30, true, 3), (31, true, 14), (32, true, 40), (33, true, 40), (34, true, 40), (35, true, 32), (36, true, 36), (37, true, 40), (38, true, 40), (39, true, 40), (41, true, 18), (42, true, 40), (43, true, 40), (44, true, 24), (47, true, 40), (48, true, 40), (49, true, 40)])
    (bcert := [(102, false, 8), (108, false, 8), (132, false, 8), (164, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse24_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
