import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2106 : Erdos1011Row := ⟨[(59, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2108 : Erdos1011Row := ⟨[(69, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2111 : Erdos1011Row := ⟨[(45, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2112 : Erdos1011Row := ⟨[(46, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2113 : Erdos1011Row := ⟨[(48, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2114 : Erdos1011Row := ⟨[(49, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2116 : Erdos1011Row := ⟨[(58, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2117 : Erdos1011Row := ⟨[(59, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2119 : Erdos1011Row := ⟨[(69, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2122 : Erdos1011Row := ⟨[(14, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2123 : Erdos1011Row := ⟨[(15, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2124 : Erdos1011Row := ⟨[(16, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2106,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2108,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2111,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2112,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2113,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2114,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2116,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2117,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2119,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2122,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2123,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2124]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2106, 2108, 2111, 2112, 2113, 2114, 2116, 2117, 2119, 2122, 2123, 2124] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2106_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2106 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2106_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2108_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2108 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2108_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2111_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2111 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2111_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2112_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2112 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2112_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2113_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2113 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2113_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2114_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2114 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2114_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2116_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2116 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2116_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2117_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2117 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2117_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2119_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2119 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2119_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2122_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2122 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2122_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2123_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2123 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2123_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2124_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2124 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2124_sub
end ProofLab.Erdos1011N41
