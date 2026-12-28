import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Sparse90
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_leaf180 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse90)
    (cert := [(1, true, 20), (2, true, 20), (3, true, 15), (4, true, 10), (5, true, 5), (6, true, 10), (8, true, 20), (9, true, 10), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 5), (14, true, 10), (15, true, 10), (18, true, 20), (19, true, 10), (20, true, 20), (21, true, 20), (22, true, 25), (23, true, 10), (24, true, 12), (25, true, 6), (26, true, 12), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 15), (32, true, 5), (34, true, 5), (35, true, 10), (36, true, 5), (39, true, 20), (42, true, 20), (43, true, 20), (44, true, 20), (46, true, 10), (47, true, 12), (48, true, 6), (49, true, 12), (50, true, 2), (51, true, 22), (52, true, 20), (53, true, 10), (54, true, 5), (55, true, 15), (56, true, 5), (57, true, 25), (58, true, 15), (59, true, 25), (60, true, 25), (61, true, 25), (62, true, 5), (63, true, 15), (64, true, 40), (69, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse90_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_leaf181 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse90)
    (cert := [(0, true, 15), (1, true, 20), (4, true, 10), (5, true, 20), (6, true, 10), (7, true, 20), (8, true, 20), (9, true, 10), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 5), (14, true, 10), (15, true, 10), (16, true, 15), (17, true, 5), (19, true, 10), (20, true, 20), (21, true, 20), (23, true, 10), (24, true, 12), (25, true, 6), (26, true, 12), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (32, true, 20), (33, true, 25), (35, true, 20), (37, true, 10), (38, true, 10), (40, true, 15), (41, true, 5), (43, true, 20), (44, true, 15), (45, true, 5), (46, true, 10), (47, true, 12), (48, true, 6), (49, true, 12), (50, true, 2), (51, true, 22), (52, true, 20), (53, true, 10), (54, true, 5), (55, true, 15), (56, true, 25), (57, true, 25), (59, true, 5), (60, true, 25), (61, true, 20), (62, true, 25), (64, true, 40), (68, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse90_subset r hr

end ProofLab.Erdos1011N41
