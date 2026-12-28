import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Sparse6
import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse6)
    (cert := [(0, true, 7), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 4), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 7), (9, true, 1), (10, true, 5), (11, true, 1), (13, true, 7), (14, true, 1), (15, true, 3), (16, true, 7), (17, true, 1), (19, true, 2), (20, true, 2), (21, true, 6), (22, true, 2), (23, true, 2), (25, true, 4), (26, true, 2), (27, true, 4), (28, true, 2), (29, true, 7), (31, true, 7), (32, true, 7), (33, true, 2), (35, true, 1), (36, true, 5), (37, true, 4), (39, true, 7), (42, true, 7), (43, true, 4), (45, true, 6), (52, true, 2), (53, true, 2), (54, true, 7), (55, true, 6), (56, true, 7), (57, true, 7), (58, true, 6), (59, true, 7), (60, true, 7), (69, true, 3), (71, true, 7), (72, true, 6), (73, true, 7), (74, true, 7), (75, true, 7), (76, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse6)
    (cert := [(0, true, 24), (4, true, 7), (8, true, 24), (10, true, 7), (12, true, 14), (13, true, 24), (15, true, 7), (18, true, 10), (19, true, 5), (20, true, 5), (21, true, 15), (22, true, 5), (23, true, 5), (24, true, 8), (25, true, 7), (27, true, 10), (28, true, 5), (30, true, 156), (33, true, 5), (34, true, 1), (35, true, 7), (36, true, 7), (38, true, 10), (40, true, 24), (41, true, 12), (44, true, 10), (46, true, 24), (47, true, 12), (48, true, 12), (49, true, 12), (50, true, 24), (51, true, 12), (52, true, 5), (53, true, 24), (54, true, 24), (55, true, 24), (56, true, 24), (57, true, 24), (58, true, 24), (59, true, 14), (61, true, 12), (62, true, 12), (63, true, 12), (64, true, 12), (65, true, 12), (66, true, 12), (67, true, 12), (68, true, 12), (72, false, 156)])
    (bcert := [(1126, false, 12), (1134, false, 12), (1142, false, 12), (1156, false, 12), (1157, false, 12), (1158, false, 12), (1160, false, 12), (1161, false, 12), (1164, false, 12), (1166, false, 12), (1190, false, 12), (1206, false, 12), (1254, false, 12), (1262, false, 12), (1284, false, 12), (1286, false, 12), (1292, false, 12), (1294, false, 12), (1382, false, 12), (1390, false, 12), (1412, false, 12), (1414, false, 12), (1420, false, 12), (1422, false, 12), (1638, false, 12), (1654, false, 12), (1668, false, 12), (1669, false, 12), (1670, false, 12), (1672, false, 12), (1673, false, 12), (1702, false, 12), (1718, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
