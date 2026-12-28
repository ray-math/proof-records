import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse23
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse23)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 10), (4, true, 12), (6, true, 2), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 12), (15, true, 12), (16, true, 12), (17, true, 8), (18, true, 2), (19, true, 12), (20, true, 98), (22, true, 12), (23, true, 12), (24, true, 12), (27, true, 12), (29, true, 10), (30, true, 24), (31, true, 24), (32, true, 24), (33, true, 18), (34, true, 18), (35, true, 18), (36, true, 6), (37, true, 24), (38, true, 4), (39, true, 6), (40, true, 10), (41, true, 4), (42, true, 6), (43, true, 8), (44, true, 2), (45, true, 10), (46, true, 5), (47, true, 1), (48, true, 12), (49, true, 12), (50, true, 12), (51, true, 2), (52, true, 12), (53, true, 12), (54, true, 12), (55, true, 12), (56, false, 12), (58, true, 12), (62, true, 12), (63, false, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse23_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse23)
    (cert := [(5, true, 1), (21, true, 2), (24, true, 2), (25, true, 1), (26, true, 1), (27, true, 2), (28, true, 1), (56, false, 1), (57, true, 2), (58, true, 2), (60, false, 1), (61, false, 1), (63, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse23_subset r hr

end ProofLab.Erdos1011N41
