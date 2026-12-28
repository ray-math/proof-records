import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Sparse5
import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse5)
    (cert := [(0, true, 10), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 5), (5, true, 1), (6, true, 2), (7, true, 2), (8, true, 10), (10, true, 1), (11, true, 10), (12, true, 7), (13, true, 2), (14, true, 10), (15, true, 2), (17, true, 3), (18, true, 10), (19, true, 2), (20, true, 3), (21, true, 3), (22, true, 9), (23, true, 3), (24, true, 3), (25, true, 5), (26, true, 4), (27, true, 6), (28, true, 3), (29, true, 8), (31, true, 9), (33, true, 10), (34, true, 3), (35, true, 2), (36, true, 7), (37, true, 5), (38, true, 1), (39, true, 10), (40, true, 10), (41, true, 6), (43, true, 8), (44, true, 3), (45, true, 2), (46, true, 10), (47, true, 8), (48, true, 9), (49, true, 10), (50, true, 8), (51, true, 10), (52, true, 10), (54, true, 4), (56, true, 10), (57, true, 8), (58, true, 9), (59, true, 10), (60, false, 8), (61, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse5)
    (cert := [(0, true, 10), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 5), (5, true, 1), (6, true, 2), (7, true, 2), (8, true, 10), (9, true, 2), (10, true, 1), (12, true, 7), (14, true, 10), (15, true, 2), (16, true, 10), (17, true, 3), (18, true, 10), (19, true, 2), (20, true, 3), (21, true, 3), (22, true, 9), (23, true, 3), (24, true, 3), (25, true, 5), (26, true, 4), (27, true, 6), (28, true, 3), (30, true, 10), (31, true, 9), (32, true, 8), (34, true, 3), (35, true, 2), (36, true, 7), (37, true, 5), (38, true, 1), (39, true, 10), (40, true, 10), (42, true, 6), (43, true, 8), (44, true, 3), (45, true, 8), (46, true, 10), (47, true, 8), (48, true, 9), (49, true, 10), (50, true, 2), (51, true, 10), (52, true, 10), (53, true, 4), (56, true, 10), (57, true, 8), (58, true, 9), (59, true, 10), (60, true, 10), (61, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
