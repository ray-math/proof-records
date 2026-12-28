import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2191 : Erdos1011Row := ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2192 : Erdos1011Row := ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2193 : Erdos1011Row := ⟨[(78, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2194 : Erdos1011Row := ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2197 : Erdos1011Row := ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2199 : Erdos1011Row := ⟨[(8, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2200 : Erdos1011Row := ⟨[(9, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2201 : Erdos1011Row := ⟨[(37, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2202 : Erdos1011Row := ⟨[(38, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2203 : Erdos1011Row := ⟨[(39, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2204 : Erdos1011Row := ⟨[(78, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2205 : Erdos1011Row := ⟨[(79, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2191,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2192,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2193,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2194,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2197,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2199,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2200,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2201,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2202,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2203,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2204,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2205]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2191, 2192, 2193, 2194, 2197, 2199, 2200, 2201, 2202, 2203, 2204, 2205] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2191_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2191 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2191_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2192_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2192 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2192_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2193_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2193 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2193_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2194_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2194 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2194_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2197_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2197 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2197_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2199_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2199 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2199_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2200_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2200 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2200_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2201_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2201 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2201_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2202_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2202 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2202_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2203_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2203 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2203_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2204_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2204 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2204_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2205_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2205 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2205_sub
end ProofLab.Erdos1011N41
