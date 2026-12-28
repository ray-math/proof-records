import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 33). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf66 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 10), (21, true, 10), (36, true, 6), (97, true, 2), (98, true, 2), (128, true, 4), (150, true, 6), (179, true, 4), (195, true, 6), (203, true, 6), (210, true, 2), (211, true, 4), (213, true, 6), (215, true, 6), (220, true, 4), (241, true, 6), (262, true, 4), (269, true, 4), (275, true, 4), (298, true, 6), (321, true, 4), (324, true, 2), (328, true, 2), (332, true, 4), (345, true, 6), (357, true, 6), (368, true, 12), (380, true, 6), (402, true, 4), (413, true, 4), (423, true, 10), (478, true, 3), (662, true, 4), (663, true, 10), (664, true, 10), (665, true, 10), (666, true, 10), (667, true, 6), (669, true, 4), (2380, true, 6), (2381, true, 2), (2382, true, 6), (2383, false, 12), (2384, false, 46), (2386, true, 6), (2387, true, 6)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf67 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 4), (36, true, 2), (47, true, 2), (51, true, 2), (66, true, 4), (69, true, 4), (91, true, 2), (122, true, 2), (171, true, 2), (195, true, 4), (203, true, 4), (205, true, 2), (208, true, 2), (211, true, 8), (213, true, 4), (214, true, 2), (215, true, 2), (216, true, 4), (217, true, 2), (245, true, 2), (248, true, 2), (259, true, 2), (301, true, 2), (308, true, 2), (315, true, 2), (370, true, 2), (374, true, 2), (385, true, 4), (396, true, 4), (413, true, 2), (424, true, 2), (438, true, 1), (662, true, 4), (663, true, 4), (664, true, 4), (665, true, 4), (666, true, 4), (667, true, 2), (696, true, 2), (2379, false, 2), (2380, true, 2), (2382, true, 2), (2383, false, 2), (2384, true, 2), (2385, false, 20), (2386, false, 14)]
    [(102, false, 2), (108, false, 2), (116, false, 2)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
