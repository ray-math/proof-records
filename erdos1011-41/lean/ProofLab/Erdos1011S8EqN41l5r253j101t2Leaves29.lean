import ProofLab.Erdos1011S8EqN41l5r253j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T2 잎 2개 (파트 29). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_leaf58 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t2Rows [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 36), (21, true, 16), (36, true, 10), (39, true, 10), (46, true, 10), (66, true, 10), (69, true, 10), (97, true, 6), (129, true, 6), (153, true, 10), (179, true, 2), (182, true, 4), (195, true, 10), (205, true, 26), (210, true, 10), (215, true, 10), (231, true, 6), (244, true, 26), (248, true, 26), (258, true, 16), (267, true, 2), (271, true, 4), (288, true, 6), (303, true, 26), (305, true, 26), (317, true, 16), (328, true, 6), (353, true, 6), (371, true, 10), (373, true, 26), (380, true, 26), (400, true, 16), (418, true, 6), (478, true, 5), (662, true, 36), (663, true, 36), (664, true, 36), (665, true, 26), (666, true, 36), (667, true, 10), (670, true, 6), (803, true, 10), (820, true, 10), (823, true, 10), (826, true, 10), (831, true, 10), (857, true, 10), (2349, true, 10), (2350, false, 68), (2351, true, 36), (2352, true, 10), (2353, false, 94), (2354, true, 10), (2355, false, 82)]
    [(1126, false, 10), (1134, false, 10), (1142, false, 10), (1158, false, 10), (1190, false, 10), (1222, false, 10), (1254, false, 10), (1262, false, 10), (1270, false, 10)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_leaf59 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t2Rows [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 12), (11, true, 10), (21, true, 2), (23, true, 2), (36, true, 10), (39, true, 2), (46, true, 10), (66, true, 10), (69, true, 10), (97, true, 2), (133, true, 2), (153, true, 10), (175, true, 2), (179, true, 2), (189, true, 2), (195, true, 10), (211, true, 10), (216, true, 2), (217, true, 8), (220, true, 2), (264, true, 2), (267, true, 2), (278, true, 2), (333, true, 2), (368, true, 6), (370, true, 4), (406, true, 2), (410, true, 2), (425, true, 2), (478, true, 5), (662, true, 12), (663, true, 10), (664, true, 10), (666, true, 10), (672, true, 2), (2349, true, 10), (2351, true, 2), (2352, true, 12), (2354, true, 12), (2355, true, 12)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
