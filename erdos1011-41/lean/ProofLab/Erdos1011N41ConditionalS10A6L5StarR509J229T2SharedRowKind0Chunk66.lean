import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2105 : Erdos1011Row := ⟨[(58, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2107 : Erdos1011Row := ⟨[(68, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2111 : Erdos1011Row := ⟨[(45, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2112 : Erdos1011Row := ⟨[(46, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2113 : Erdos1011Row := ⟨[(48, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2114 : Erdos1011Row := ⟨[(49, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2116 : Erdos1011Row := ⟨[(58, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2118 : Erdos1011Row := ⟨[(68, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2123 : Erdos1011Row := ⟨[(15, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2124 : Erdos1011Row := ⟨[(16, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2127 : Erdos1011Row := ⟨[(45, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2128 : Erdos1011Row := ⟨[(46, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2105,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2107,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2111,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2112,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2113,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2114,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2116,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2118,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2123,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2124,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2127,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2128]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [2105, 2107, 2111, 2112, 2113, 2114, 2116, 2118, 2123, 2124, 2127, 2128] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2105_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2105 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2105_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2107_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2107 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2107_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2111_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2111 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2111_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2112_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2112 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2112_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2113_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2113 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2113_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2114_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2114 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2114_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2116_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2116 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2116_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2118_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2118 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2118_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2123_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2123 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2123_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2124_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2124 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2124_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2127_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2127 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2127_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2128_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2128 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2128_sub
end ProofLab.Erdos1011N41
