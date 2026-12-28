import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Sparse10
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse10)
    (cert := [(0, true, 10), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 5), (5, true, 2), (7, true, 2), (8, true, 10), (9, true, 2), (10, true, 10), (12, true, 2), (13, true, 10), (14, true, 2), (15, true, 10), (16, true, 7), (17, true, 10), (18, true, 2), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 6), (23, true, 3), (24, true, 3), (25, true, 2), (26, true, 7), (27, true, 6), (28, true, 9), (29, true, 8), (31, true, 3), (32, true, 8), (33, true, 3), (34, true, 7), (35, true, 2), (36, true, 1), (37, true, 5), (38, true, 10), (39, true, 10), (40, true, 6), (41, true, 8), (42, true, 3), (43, true, 10), (44, true, 10), (45, true, 4), (46, true, 10), (47, true, 8), (48, true, 8), (49, true, 10), (50, true, 10), (52, true, 4), (55, true, 8), (56, true, 9), (57, false, 8), (58, true, 20), (59, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse10)
    (cert := [(0, true, 7), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 4), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 7), (9, true, 1), (11, true, 2), (12, true, 1), (13, true, 7), (14, true, 1), (15, true, 7), (16, true, 5), (17, true, 7), (18, true, 1), (19, true, 2), (20, true, 2), (21, true, 3), (22, true, 3), (23, true, 2), (24, true, 2), (25, true, 1), (26, true, 5), (27, true, 4), (28, true, 7), (30, true, 7), (31, true, 2), (32, true, 6), (33, true, 2), (34, true, 5), (35, true, 1), (37, true, 4), (38, true, 7), (39, true, 7), (40, true, 4), (41, true, 6), (42, true, 2), (43, true, 7), (44, true, 7), (45, true, 3), (46, true, 7), (47, true, 6), (48, true, 6), (49, true, 7), (50, true, 7), (51, true, 3), (55, true, 6), (56, true, 7), (57, false, 6), (58, true, 14), (59, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
