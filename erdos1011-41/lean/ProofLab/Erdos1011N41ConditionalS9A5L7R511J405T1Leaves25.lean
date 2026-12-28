import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse25
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse25)
    (cert := [(0, true, 32), (1, true, 98), (2, true, 106), (3, true, 122), (4, true, 138), (5, true, 106), (6, true, 122), (7, true, 106), (8, true, 106), (9, true, 16), (10, true, 16), (11, true, 16), (12, true, 24), (13, true, 82), (14, true, 106), (15, true, 24), (16, true, 32), (17, true, 106), (18, true, 106), (19, true, 106), (20, true, 32), (21, true, 32), (22, true, 32), (23, true, 30), (24, true, 2), (25, true, 32), (26, true, 32), (27, true, 32), (28, true, 32), (29, true, 106), (30, true, 8), (31, true, 32), (32, true, 32), (33, true, 22), (34, true, 10), (35, true, 12), (36, true, 20), (37, true, 8), (38, true, 8), (39, true, 45), (40, true, 138), (41, true, 32), (42, true, 138), (43, true, 138), (44, true, 138), (45, true, 138), (46, true, 138), (47, true, 138), (48, true, 106), (49, true, 32), (50, true, 106), (51, true, 106), (52, true, 66), (53, true, 90), (54, true, 106)])
    (bcert := [(102, false, 8), (108, false, 8), (132, false, 8), (164, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse25_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
