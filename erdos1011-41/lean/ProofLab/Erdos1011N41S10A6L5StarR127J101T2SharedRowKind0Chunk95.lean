import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2027 : Erdos1011Row := ⟨[(69, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2028 : Erdos1011Row := ⟨[(89, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2030 : Erdos1011Row := ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2031 : Erdos1011Row := ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2035 : Erdos1011Row := ⟨[(58, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2036 : Erdos1011Row := ⟨[(59, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2038 : Erdos1011Row := ⟨[(69, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2040 : Erdos1011Row := ⟨[(968, (1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (56, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2043 : Erdos1011Row := ⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2044 : Erdos1011Row := ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2046 : Erdos1011Row := ⟨[(58, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2047 : Erdos1011Row := ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk95 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2027,n41SharedS10A6L5StarR127J101T2Kind0Row2028,n41SharedS10A6L5StarR127J101T2Kind0Row2030,n41SharedS10A6L5StarR127J101T2Kind0Row2031,n41SharedS10A6L5StarR127J101T2Kind0Row2035,n41SharedS10A6L5StarR127J101T2Kind0Row2036,n41SharedS10A6L5StarR127J101T2Kind0Row2038,n41SharedS10A6L5StarR127J101T2Kind0Row2040,n41SharedS10A6L5StarR127J101T2Kind0Row2043,n41SharedS10A6L5StarR127J101T2Kind0Row2044,n41SharedS10A6L5StarR127J101T2Kind0Row2046,n41SharedS10A6L5StarR127J101T2Kind0Row2047]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk95_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk95 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2027, 2028, 2030, 2031, 2035, 2036, 2038, 2040, 2043, 2044, 2046, 2047] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk95_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk95, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk95_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2027_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2027 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk95_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2027_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2028_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2028 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk95_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2028_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2030_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2030 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk95_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2030_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2031_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2031 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk95_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2031_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2035_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2035 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk95_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2035_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2036_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2036 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk95_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2036_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2038_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2038 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk95_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2038_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2040_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2040 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk95_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2040_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2043_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2043 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk95_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2043_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2044_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2044 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk95_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2044_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2046_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2046 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk95_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2046_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2047_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2047 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk95_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2047_sub
end ProofLab.Erdos1011N41
