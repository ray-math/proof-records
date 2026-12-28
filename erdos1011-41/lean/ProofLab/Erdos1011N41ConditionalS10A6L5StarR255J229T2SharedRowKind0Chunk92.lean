import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2298 : Erdos1011Row := ⟨[(58, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2299 : Erdos1011Row := ⟨[(59, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2300 : Erdos1011Row := ⟨[(78, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2301 : Erdos1011Row := ⟨[(79, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2302 : Erdos1011Row := ⟨[(89, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2304 : Erdos1011Row := ⟨[(35, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2305 : Erdos1011Row := ⟨[(37, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2306 : Erdos1011Row := ⟨[(38, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2307 : Erdos1011Row := ⟨[(39, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2310 : Erdos1011Row := ⟨[(59, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2311 : Erdos1011Row := ⟨[(78, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2312 : Erdos1011Row := ⟨[(79, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2298,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2299,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2300,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2301,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2302,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2304,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2305,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2306,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2307,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2310,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2311,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2312]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2298, 2299, 2300, 2301, 2302, 2304, 2305, 2306, 2307, 2310, 2311, 2312] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2298_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2298 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2298_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2299_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2299 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2299_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2300_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2300 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2300_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2301_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2301 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2301_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2302_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2302 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2302_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2304_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2304 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2304_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2305_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2305 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2305_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2306_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2306 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2306_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2307_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2307 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2307_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2310_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2310 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2310_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2311_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2311 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2311_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2312_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2312 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2312_sub
end ProofLab.Erdos1011N41
