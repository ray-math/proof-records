import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Other24 : List Erdos1011Row := [⟨[(1261, (-1 : Int)), (1293, (-1 : Int)), (1389, (-1 : Int)), (1421, (-1 : Int)), (1517, (-1 : Int)), (1549, (-1 : Int)), (1773, (-1 : Int)), (1805, (-1 : Int)), (1901, (-1 : Int)), (1933, (-1 : Int)), (2029, (-1 : Int)), (2, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int)), (261, (1 : Int)), (264, (1 : Int)), (265, (1 : Int)), (389, (1 : Int)), (392, (1 : Int)), (393, (1 : Int)), (517, (1 : Int)), (520, (1 : Int)), (521, (1 : Int)), (629, (1 : Int)), (632, (1 : Int)), (633, (1 : Int)), (680, (1 : Int)), (696, (1 : Int)), (741, (1 : Int)), (744, (1 : Int)), (745, (1 : Int)), (757, (1 : Int)), (760, (1 : Int)), (761, (1 : Int)), (773, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (808, (1 : Int)), (824, (1 : Int)), (869, (1 : Int)), (872, (1 : Int)), (873, (1 : Int)), (885, (1 : Int)), (888, (1 : Int)), (889, (1 : Int)), (901, (1 : Int)), (904, (1 : Int)), (905, (1 : Int)), (936, (1 : Int)), (952, (1 : Int)), (997, (1 : Int)), (1000, (1 : Int)), (1001, (1 : Int)), (1013, (1 : Int)), (1016, (1 : Int)), (1029, (1 : Int)), (1032, (1 : Int)), (1064, (1 : Int))], none, some (43 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Other24_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Other24, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  simp only [n41SharedConditionalS10A5L7R1013J405T2Other24,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 1, 2, 2, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel

def n41SharedConditionalS10A5L7R1013J405T2Other24Row : Erdos1011Row := ⟨[(1261, (-1 : Int)), (1293, (-1 : Int)), (1389, (-1 : Int)), (1421, (-1 : Int)), (1517, (-1 : Int)), (1549, (-1 : Int)), (1773, (-1 : Int)), (1805, (-1 : Int)), (1901, (-1 : Int)), (1933, (-1 : Int)), (2029, (-1 : Int)), (2, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int)), (261, (1 : Int)), (264, (1 : Int)), (265, (1 : Int)), (389, (1 : Int)), (392, (1 : Int)), (393, (1 : Int)), (517, (1 : Int)), (520, (1 : Int)), (521, (1 : Int)), (629, (1 : Int)), (632, (1 : Int)), (633, (1 : Int)), (680, (1 : Int)), (696, (1 : Int)), (741, (1 : Int)), (744, (1 : Int)), (745, (1 : Int)), (757, (1 : Int)), (760, (1 : Int)), (761, (1 : Int)), (773, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (808, (1 : Int)), (824, (1 : Int)), (869, (1 : Int)), (872, (1 : Int)), (873, (1 : Int)), (885, (1 : Int)), (888, (1 : Int)), (889, (1 : Int)), (901, (1 : Int)), (904, (1 : Int)), (905, (1 : Int)), (936, (1 : Int)), (952, (1 : Int)), (997, (1 : Int)), (1000, (1 : Int)), (1001, (1 : Int)), (1013, (1 : Int)), (1016, (1 : Int)), (1029, (1 : Int)), (1032, (1 : Int)), (1064, (1 : Int))], none, some (43 : Int)⟩
theorem n41SharedConditionalS10A5L7R1013J405T2Other24Row_sub : n41SharedConditionalS10A5L7R1013J405T2Other24Row ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Other24_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Other24Row_sub
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Other25 : List Erdos1011Row := [⟨[(1165, (-1 : Int)), (1286, (-1 : Int)), (1292, (-1 : Int)), (1293, (-1 : Int)), (1294, (-1 : Int)), (1414, (-1 : Int)), (1420, (-1 : Int)), (1421, (-1 : Int)), (1422, (-1 : Int)), (1542, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1677, (-1 : Int)), (1798, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1926, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (2054, (-1 : Int)), (2060, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (184, (1 : Int)), (296, (1 : Int)), (312, (1 : Int)), (424, (1 : Int)), (440, (1 : Int)), (552, (1 : Int)), (568, (1 : Int)), (617, (1 : Int)), (632, (1 : Int)), (633, (1 : Int)), (645, (1 : Int)), (649, (1 : Int)), (696, (1 : Int)), (744, (1 : Int)), (745, (1 : Int)), (760, (1 : Int)), (761, (1 : Int)), (772, (1 : Int)), (773, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (808, (1 : Int)), (824, (1 : Int)), (872, (1 : Int)), (873, (1 : Int)), (888, (1 : Int)), (889, (1 : Int)), (900, (1 : Int)), (901, (1 : Int)), (904, (1 : Int)), (905, (1 : Int)), (936, (1 : Int)), (952, (1 : Int)), (1000, (1 : Int)), (1001, (1 : Int)), (1016, (1 : Int)), (1028, (1 : Int)), (1029, (1 : Int)), (1032, (1 : Int)), (1064, (1 : Int))], none, some (39 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Other25_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Other25, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  simp only [n41SharedConditionalS10A5L7R1013J405T2Other25,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 2, 1, 0, 2, 1, 0, 0, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel

def n41SharedConditionalS10A5L7R1013J405T2Other25Row : Erdos1011Row := ⟨[(1165, (-1 : Int)), (1286, (-1 : Int)), (1292, (-1 : Int)), (1293, (-1 : Int)), (1294, (-1 : Int)), (1414, (-1 : Int)), (1420, (-1 : Int)), (1421, (-1 : Int)), (1422, (-1 : Int)), (1542, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1677, (-1 : Int)), (1798, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1926, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (2054, (-1 : Int)), (2060, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (184, (1 : Int)), (296, (1 : Int)), (312, (1 : Int)), (424, (1 : Int)), (440, (1 : Int)), (552, (1 : Int)), (568, (1 : Int)), (617, (1 : Int)), (632, (1 : Int)), (633, (1 : Int)), (645, (1 : Int)), (649, (1 : Int)), (696, (1 : Int)), (744, (1 : Int)), (745, (1 : Int)), (760, (1 : Int)), (761, (1 : Int)), (772, (1 : Int)), (773, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (808, (1 : Int)), (824, (1 : Int)), (872, (1 : Int)), (873, (1 : Int)), (888, (1 : Int)), (889, (1 : Int)), (900, (1 : Int)), (901, (1 : Int)), (904, (1 : Int)), (905, (1 : Int)), (936, (1 : Int)), (952, (1 : Int)), (1000, (1 : Int)), (1001, (1 : Int)), (1016, (1 : Int)), (1028, (1 : Int)), (1029, (1 : Int)), (1032, (1 : Int)), (1064, (1 : Int))], none, some (39 : Int)⟩
theorem n41SharedConditionalS10A5L7R1013J405T2Other25Row_sub : n41SharedConditionalS10A5L7R1013J405T2Other25Row ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Other25_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Other25Row_sub
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Other26 : List Erdos1011Row := [⟨[(13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int)), (137, (1 : Int)), (237, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (365, (1 : Int)), (389, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (493, (1 : Int)), (517, (1 : Int)), (521, (1 : Int)), (525, (1 : Int)), (617, (1 : Int)), (629, (1 : Int)), (633, (1 : Int)), (649, (1 : Int)), (741, (1 : Int)), (745, (1 : Int)), (749, (1 : Int)), (757, (1 : Int)), (761, (1 : Int)), (773, (1 : Int)), (777, (1 : Int)), (781, (1 : Int)), (869, (1 : Int)), (873, (1 : Int)), (877, (1 : Int)), (885, (1 : Int)), (889, (1 : Int)), (901, (1 : Int)), (905, (1 : Int)), (909, (1 : Int)), (997, (1 : Int)), (1001, (1 : Int)), (1005, (1 : Int)), (1013, (1 : Int)), (1029, (1 : Int))], none, some (37 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Other26_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Other26, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  simp only [n41SharedConditionalS10A5L7R1013J405T2Other26,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 2, 1, 2, 1, 2, 2, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel

def n41SharedConditionalS10A5L7R1013J405T2Other26Row : Erdos1011Row := ⟨[(13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int)), (137, (1 : Int)), (237, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (365, (1 : Int)), (389, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (493, (1 : Int)), (517, (1 : Int)), (521, (1 : Int)), (525, (1 : Int)), (617, (1 : Int)), (629, (1 : Int)), (633, (1 : Int)), (649, (1 : Int)), (741, (1 : Int)), (745, (1 : Int)), (749, (1 : Int)), (757, (1 : Int)), (761, (1 : Int)), (773, (1 : Int)), (777, (1 : Int)), (781, (1 : Int)), (869, (1 : Int)), (873, (1 : Int)), (877, (1 : Int)), (885, (1 : Int)), (889, (1 : Int)), (901, (1 : Int)), (905, (1 : Int)), (909, (1 : Int)), (997, (1 : Int)), (1001, (1 : Int)), (1005, (1 : Int)), (1013, (1 : Int)), (1029, (1 : Int))], none, some (37 : Int)⟩
theorem n41SharedConditionalS10A5L7R1013J405T2Other26Row_sub : n41SharedConditionalS10A5L7R1013J405T2Other26Row ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Other26_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Other26Row_sub
end ProofLab.Erdos1011N41
