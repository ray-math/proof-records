import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2273 : Erdos1011Row := ⟨[(78, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2274 : Erdos1011Row := ⟨[(79, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2279 : Erdos1011Row := ⟨[(28, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2280 : Erdos1011Row := ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2282 : Erdos1011Row := ⟨[(58, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2283 : Erdos1011Row := ⟨[(59, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2284 : Erdos1011Row := ⟨[(78, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2285 : Erdos1011Row := ⟨[(79, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2291 : Erdos1011Row := ⟨[(8, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2292 : Erdos1011Row := ⟨[(9, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2295 : Erdos1011Row := ⟨[(28, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2296 : Erdos1011Row := ⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2273,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2274,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2279,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2280,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2282,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2283,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2284,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2285,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2291,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2292,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2295,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2296]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2273, 2274, 2279, 2280, 2282, 2283, 2284, 2285, 2291, 2292, 2295, 2296] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2273_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2273 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2273_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2274_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2274 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2274_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2279_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2279 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2279_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2280_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2280 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2280_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2282_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2282 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2282_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2283_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2283 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2283_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2284_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2284 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2284_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2285_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2285 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2285_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2291_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2291 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2291_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2292_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2292 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2292_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2295_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2295 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2295_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2296_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2296 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2296_sub
end ProofLab.Erdos1011N41
