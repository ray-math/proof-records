import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2022 : Erdos1011Row := ⟨[(79, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2027 : Erdos1011Row := ⟨[(8, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2028 : Erdos1011Row := ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2030 : Erdos1011Row := ⟨[(58, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2031 : Erdos1011Row := ⟨[(59, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2032 : Erdos1011Row := ⟨[(78, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2033 : Erdos1011Row := ⟨[(79, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2036 : Erdos1011Row := ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2037 : Erdos1011Row := ⟨[(17, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2041 : Erdos1011Row := ⟨[(58, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2042 : Erdos1011Row := ⟨[(59, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2043 : Erdos1011Row := ⟨[(78, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row2022,n41SharedConditionalS10A5L5R255J229T2Kind0Row2027,n41SharedConditionalS10A5L5R255J229T2Kind0Row2028,n41SharedConditionalS10A5L5R255J229T2Kind0Row2030,n41SharedConditionalS10A5L5R255J229T2Kind0Row2031,n41SharedConditionalS10A5L5R255J229T2Kind0Row2032,n41SharedConditionalS10A5L5R255J229T2Kind0Row2033,n41SharedConditionalS10A5L5R255J229T2Kind0Row2036,n41SharedConditionalS10A5L5R255J229T2Kind0Row2037,n41SharedConditionalS10A5L5R255J229T2Kind0Row2041,n41SharedConditionalS10A5L5R255J229T2Kind0Row2042,n41SharedConditionalS10A5L5R255J229T2Kind0Row2043]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [2022, 2027, 2028, 2030, 2031, 2032, 2033, 2036, 2037, 2041, 2042, 2043] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2022_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2022 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2022_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2027_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2027 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2027_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2028_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2028 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2028_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2030_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2030 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2030_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2031_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2031 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2031_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2032_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2032 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2032_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2033_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2033 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2033_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2036_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2036 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2036_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2037_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2037 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2037_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2041_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2041 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2041_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2042_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2042 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2042_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2043_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2043 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2043_sub
end ProofLab.Erdos1011N41
