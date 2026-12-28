import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row2026 : Erdos1011Row := ⟨[(7, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row2027 : Erdos1011Row := ⟨[(8, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row2028 : Erdos1011Row := ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row2029 : Erdos1011Row := ⟨[(57, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row2030 : Erdos1011Row := ⟨[(58, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row2031 : Erdos1011Row := ⟨[(59, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row2036 : Erdos1011Row := ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row2042 : Erdos1011Row := ⟨[(59, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row2048 : Erdos1011Row := ⟨[(27, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row2049 : Erdos1011Row := ⟨[(28, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row2050 : Erdos1011Row := ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row2051 : Erdos1011Row := ⟨[(57, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk59 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row2026,n41SharedS10A5L5R127J101T5Kind0Row2027,n41SharedS10A5L5R127J101T5Kind0Row2028,n41SharedS10A5L5R127J101T5Kind0Row2029,n41SharedS10A5L5R127J101T5Kind0Row2030,n41SharedS10A5L5R127J101T5Kind0Row2031,n41SharedS10A5L5R127J101T5Kind0Row2036,n41SharedS10A5L5R127J101T5Kind0Row2042,n41SharedS10A5L5R127J101T5Kind0Row2048,n41SharedS10A5L5R127J101T5Kind0Row2049,n41SharedS10A5L5R127J101T5Kind0Row2050,n41SharedS10A5L5R127J101T5Kind0Row2051]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk59_eq : n41SharedS10A5L5R127J101T5Kind0Chunk59 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [2026, 2027, 2028, 2029, 2030, 2031, 2036, 2042, 2048, 2049, 2050, 2051] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk59_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk59, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk59_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row2026_sub : n41SharedS10A5L5R127J101T5Kind0Row2026 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk59_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row2026_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row2027_sub : n41SharedS10A5L5R127J101T5Kind0Row2027 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row2027_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row2028_sub : n41SharedS10A5L5R127J101T5Kind0Row2028 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row2028_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row2029_sub : n41SharedS10A5L5R127J101T5Kind0Row2029 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row2029_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row2030_sub : n41SharedS10A5L5R127J101T5Kind0Row2030 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row2030_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row2031_sub : n41SharedS10A5L5R127J101T5Kind0Row2031 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row2031_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row2036_sub : n41SharedS10A5L5R127J101T5Kind0Row2036 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row2036_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row2042_sub : n41SharedS10A5L5R127J101T5Kind0Row2042 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row2042_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row2048_sub : n41SharedS10A5L5R127J101T5Kind0Row2048 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row2048_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row2049_sub : n41SharedS10A5L5R127J101T5Kind0Row2049 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row2049_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row2050_sub : n41SharedS10A5L5R127J101T5Kind0Row2050 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row2050_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row2051_sub : n41SharedS10A5L5R127J101T5Kind0Row2051 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row2051_sub
end ProofLab.Erdos1011N41
