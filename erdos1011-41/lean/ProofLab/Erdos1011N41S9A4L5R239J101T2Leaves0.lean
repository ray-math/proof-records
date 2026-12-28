import ProofLab.Erdos1011N41S9A4L5R239J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R239J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 239 101 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 239 101 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R239J101t2_sparse0)
    (cert := [(0, true, 24732), (1, true, 1797), (2, true, 12973), (3, true, 24537), (4, true, 2036), (5, true, 3025), (6, true, 14770), (7, true, 5407), (8, true, 6230), (9, true, 10800), (10, true, 11190), (11, true, 3371), (12, true, 2382), (13, true, 2310), (14, true, 8540), (15, true, 195), (16, true, 195), (17, true, 7550), (18, true, 195), (19, true, 3970), (20, true, 3580), (21, true, 599), (22, true, 8540), (23, true, 794), (24, true, 599), (25, true, 599), (26, true, 794), (27, true, 195), (28, true, 794), (29, true, 599), (30, true, 599), (31, true, 794), (32, true, 195), (33, true, 794), (34, true, 599), (35, true, 8540), (36, true, 8540), (37, true, 6425), (38, true, 6425), (39, true, 12770), (40, true, 7550), (41, true, 9767), (42, true, 7550), (43, true, 7220), (44, true, 330), (45, true, 9767), (46, true, 7550), (47, true, 7220), (48, true, 330), (49, true, 660), (50, true, 6890), (51, true, 7550), (52, true, 8540), (53, true, 6829), (54, true, 11962), (55, true, 6829), (56, true, 17080), (57, true, 9363), (58, true, 9363), (59, true, 9363), (60, true, 7550), (61, true, 990), (62, true, 24732), (63, true, 24732), (64, true, 24732), (65, true, 17182), (66, true, 24732), (67, true, 14770), (68, true, 19729), (69, true, 195), (70, true, 195), (71, true, 9767), (72, true, 9767), (73, true, 9363), (74, true, 9363), (75, true, 9363), (76, true, 9962), (77, true, 9767), (78, true, 9168), (79, true, 599), (80, true, 195)])
    (bcert := [(1140, false, 9767), (1142, false, 9767), (1144, false, 9767), (1172, false, 9767), (1176, false, 9767), (1204, false, 9767), (1208, false, 9767), (1236, false, 9767), (1240, false, 9767), (1268, false, 9767), (1270, false, 9767), (1272, false, 404), (1300, false, 404), (1304, false, 404), (1332, false, 404), (1336, false, 404), (1364, false, 404), (1380, false, 9962), (1381, false, 9962), (1382, false, 9962), (1384, false, 9962), (1385, false, 9962), (1388, false, 9962), (1390, false, 9962), (1412, false, 9962), (1413, false, 9962), (1414, false, 195), (1416, false, 9962), (1417, false, 9962), (1444, false, 9962), (1445, false, 9962), (1446, false, 195), (1448, false, 9962), (1449, false, 9962), (1476, false, 9962), (1477, false, 9962), (1478, false, 195), (1480, false, 9962), (1508, false, 9962), (1509, false, 599), (1510, false, 9962), (1512, false, 599), (1513, false, 599), (1516, false, 9962), (1518, false, 9962), (1540, false, 599), (1541, false, 599), (1544, false, 599), (1572, false, 599), (1573, false, 599), (1576, false, 599), (1604, false, 599)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R239J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
