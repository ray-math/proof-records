import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Sparse12
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse12)
    (cert := [(0, true, 26), (1, true, 12), (2, true, 34), (3, true, 42), (4, true, 22), (5, true, 37), (6, true, 55), (7, true, 5), (8, true, 42), (9, true, 28), (10, true, 42), (11, true, 42), (12, true, 42), (13, true, 36), (14, true, 21), (15, true, 21), (16, true, 37), (17, true, 26), (18, true, 21), (19, true, 6), (20, true, 21), (21, true, 1), (22, true, 31), (23, true, 31), (24, true, 8), (25, true, 42), (26, true, 21), (27, true, 12), (28, true, 21), (29, true, 5), (30, true, 29), (31, true, 29), (32, true, 42), (33, true, 12), (34, true, 12), (35, true, 42), (36, true, 42), (37, true, 2), (38, true, 18), (39, true, 24), (40, true, 6), (41, true, 6), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 6), (46, true, 6), (47, true, 12), (48, true, 2), (49, true, 10), (50, true, 12), (51, true, 12), (52, true, 6), (53, true, 6), (54, true, 21), (55, true, 60), (56, true, 18), (57, true, 60), (58, true, 60), (59, true, 60), (60, true, 36), (61, true, 60), (62, true, 20), (63, true, 22), (64, true, 8), (65, true, 2), (66, true, 8), (67, true, 8), (68, true, 8), (69, true, 2), (70, true, 10), (71, true, 12), (72, true, 10), (73, true, 12), (74, true, 10), (75, true, 6), (76, true, 2), (77, true, 42), (78, true, 42)])
    (bcert := [(1132, false, 12), (1133, false, 12), (1134, false, 12), (1156, false, 10), (1157, false, 10), (1158, false, 10), (1160, false, 10), (1161, false, 10), (1196, false, 12), (1197, false, 12), (1198, false, 10), (1260, false, 12), (1261, false, 4), (1262, false, 12), (1284, false, 10), (1285, false, 2), (1286, false, 10), (1288, false, 2), (1289, false, 2), (1388, false, 12), (1390, false, 12), (1412, false, 10), (1414, false, 10), (1452, false, 2), (1644, false, 12), (1645, false, 12), (1646, false, 10), (1668, false, 10), (1669, false, 10), (1670, false, 8), (1672, false, 10), (1673, false, 10), (1708, false, 12), (1709, false, 12), (1710, false, 10), (1772, false, 4), (1773, false, 4), (1774, false, 4), (1796, false, 2), (1797, false, 2), (1798, false, 2), (1800, false, 2), (1801, false, 2), (1900, false, 2), (1964, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
