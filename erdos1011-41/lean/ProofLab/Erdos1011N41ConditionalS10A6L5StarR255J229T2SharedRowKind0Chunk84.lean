import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2127 : Erdos1011Row := ⟨[(45, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2128 : Erdos1011Row := ⟨[(46, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2129 : Erdos1011Row := ⟨[(48, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2130 : Erdos1011Row := ⟨[(49, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2133 : Erdos1011Row := ⟨[(59, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2135 : Erdos1011Row := ⟨[(69, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2141 : Erdos1011Row := ⟨[(28, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2142 : Erdos1011Row := ⟨[(29, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2143 : Erdos1011Row := ⟨[(45, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2144 : Erdos1011Row := ⟨[(46, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2145 : Erdos1011Row := ⟨[(48, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2146 : Erdos1011Row := ⟨[(49, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2127,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2128,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2129,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2130,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2133,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2135,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2141,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2142,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2143,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2144,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2145,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2146]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2127, 2128, 2129, 2130, 2133, 2135, 2141, 2142, 2143, 2144, 2145, 2146] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2127_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2127 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2127_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2128_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2128 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2128_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2129_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2129 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2129_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2130_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2130 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2130_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2133_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2133 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2133_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2135_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2135 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2135_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2141_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2141 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2141_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2142_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2142 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2142_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2143_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2143 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2143_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2144_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2144 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2144_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2145_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2145 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2145_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2146_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2146 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2146_sub
end ProofLab.Erdos1011N41
