import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2129 : Erdos1011Row := ⟨[(48, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2130 : Erdos1011Row := ⟨[(49, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2132 : Erdos1011Row := ⟨[(58, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2134 : Erdos1011Row := ⟨[(68, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2141 : Erdos1011Row := ⟨[(28, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2143 : Erdos1011Row := ⟨[(45, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2144 : Erdos1011Row := ⟨[(46, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2145 : Erdos1011Row := ⟨[(48, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2146 : Erdos1011Row := ⟨[(49, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2148 : Erdos1011Row := ⟨[(58, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2150 : Erdos1011Row := ⟨[(68, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2153 : Erdos1011Row := ⟨[(996, (1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2129,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2130,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2132,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2134,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2141,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2143,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2144,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2145,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2146,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2148,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2150,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2153]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [2129, 2130, 2132, 2134, 2141, 2143, 2144, 2145, 2146, 2148, 2150, 2153] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2129_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2129 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2129_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2130_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2130 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2130_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2132_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2132 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2132_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2134_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2134 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2134_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2141_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2141 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2141_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2143_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2143 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2143_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2144_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2144 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2144_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2145_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2145 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2145_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2146_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2146 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2146_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2148_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2148 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2148_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2150_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2150 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2150_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2153_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2153 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2153_sub
end ProofLab.Erdos1011N41
