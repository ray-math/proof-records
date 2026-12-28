import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Sparse79
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_leaf158 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(534, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(534, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse79)
    (cert := [(0, true, 15), (1, true, 15), (2, true, 10), (3, true, 20), (4, true, 10), (6, true, 20), (7, true, 5), (8, true, 20), (9, true, 10), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 5), (14, true, 10), (15, true, 10), (17, true, 5), (19, true, 15), (20, true, 10), (21, true, 20), (22, true, 20), (23, true, 10), (24, true, 12), (25, true, 6), (26, true, 12), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (34, true, 20), (35, true, 25), (37, true, 15), (38, true, 5), (39, true, 10), (40, true, 10), (42, true, 15), (44, true, 5), (46, true, 5), (48, true, 15), (50, true, 20), (51, true, 10), (52, true, 12), (53, true, 6), (54, true, 12), (55, true, 2), (56, true, 22), (58, true, 20), (59, true, 10), (61, true, 25), (62, true, 25), (63, true, 15), (65, true, 20), (66, true, 10), (67, true, 25), (68, true, 25), (81, true, 40), (86, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse79_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_leaf159 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(534, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(534, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse79)
    (cert := [(2, true, 10), (3, true, 20), (4, true, 10), (5, true, 15), (6, true, 5), (7, true, 20), (8, true, 20), (9, true, 10), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 5), (14, true, 10), (15, true, 10), (16, true, 15), (18, true, 5), (20, true, 10), (21, true, 20), (22, true, 20), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 12), (29, true, 6), (30, true, 12), (31, true, 25), (32, true, 5), (33, true, 15), (36, true, 20), (40, true, 5), (41, true, 15), (43, true, 10), (45, true, 10), (46, true, 5), (47, true, 15), (49, true, 20), (51, true, 10), (52, true, 12), (53, true, 6), (54, true, 12), (56, true, 20), (57, true, 2), (58, true, 22), (59, true, 10), (60, true, 15), (61, true, 25), (62, true, 25), (64, true, 20), (66, true, 25), (67, true, 25), (68, true, 25), (81, true, 40), (85, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse79_subset r hr

end ProofLab.Erdos1011N41
