import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 56). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf112 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(5, true, 3), (21, true, 1), (31, true, 2), (36, true, 3), (46, true, 2), (92, true, 2), (96, true, 1), (122, true, 2), (128, true, 1), (170, true, 2), (180, true, 1), (200, true, 2), (226, true, 1), (239, true, 2), (244, true, 1), (250, true, 1), (258, true, 1), (283, true, 1), (296, true, 2), (302, true, 1), (307, true, 1), (313, true, 1), (343, true, 1), (365, true, 2), (373, true, 1), (383, true, 1), (395, true, 1), (662, true, 1), (663, true, 1), (664, true, 2), (665, true, 2), (666, true, 3), (774, true, 1), (803, true, 1), (808, true, 1), (819, true, 1), (830, true, 1), (841, true, 1), (955, true, 1), (958, true, 1), (2379, true, 2), (2380, false, 10), (2381, false, 7), (2382, false, 17), (2383, false, 3)]
    [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1261, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1), (1286, false, 1), (1316, false, 1), (1318, false, 1), (1348, false, 1), (1350, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf113 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 1), (5, true, 1), (48, true, 1), (92, true, 1), (122, true, 1), (170, true, 1), (206, true, 1), (245, true, 1), (250, true, 1), (259, true, 1), (302, true, 1), (309, true, 1), (313, true, 1), (375, true, 1), (384, true, 1), (393, true, 1), (662, true, 1), (663, true, 1), (664, true, 1), (665, true, 1), (666, true, 1), (696, true, 1), (2380, false, 3), (2381, false, 3), (2382, false, 3), (2383, true, 1), (2384, false, 6)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
