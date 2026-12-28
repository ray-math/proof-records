import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Sparse85
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_leaf170 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse85)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 5), (6, true, 5), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 5), (12, true, 5), (13, true, 5), (15, true, 10), (16, true, 5), (17, true, 10), (18, true, 5), (19, true, 6), (20, true, 3), (21, true, 6), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 10), (27, true, 10), (28, true, 20), (31, true, 10), (32, true, 10), (34, true, 10), (36, true, 10), (38, true, 10), (39, true, 10), (40, true, 5), (41, true, 6), (42, true, 3), (43, true, 6), (44, true, 1), (45, true, 11), (46, true, 10), (47, true, 5), (48, true, 10), (50, true, 10), (51, true, 5), (53, true, 5), (55, true, 5), (56, true, 10), (62, true, 20), (63, true, 10), (64, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse85_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_leaf171 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse85)
    (cert := [(0, true, 25), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 5), (6, true, 5), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 5), (11, true, 15), (12, true, 5), (13, true, 5), (14, true, 10), (16, true, 5), (17, true, 25), (18, true, 5), (19, true, 6), (20, true, 3), (21, true, 6), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 10), (27, true, 25), (29, true, 25), (30, true, 10), (32, true, 10), (33, true, 5), (35, true, 5), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 5), (41, true, 6), (42, true, 3), (43, true, 6), (44, true, 1), (45, true, 11), (46, true, 10), (47, true, 5), (48, true, 25), (49, true, 15), (50, true, 25), (51, true, 20), (52, true, 5), (53, true, 20), (54, true, 25), (55, true, 20), (56, true, 25), (62, true, 35), (63, true, 25), (64, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse85_subset r hr

end ProofLab.Erdos1011N41
