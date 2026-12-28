import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2065 : Erdos1011Row := ⟨[(69, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2066 : Erdos1011Row := ⟨[(89, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2068 : Erdos1011Row := ⟨[(35, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2069 : Erdos1011Row := ⟨[(36, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2070 : Erdos1011Row := ⟨[(38, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2071 : Erdos1011Row := ⟨[(39, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2074 : Erdos1011Row := ⟨[(59, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2076 : Erdos1011Row := ⟨[(69, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2079 : Erdos1011Row := ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2082 : Erdos1011Row := ⟨[(8, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2083 : Erdos1011Row := ⟨[(9, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2084 : Erdos1011Row := ⟨[(35, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2065,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2066,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2068,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2069,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2070,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2071,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2074,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2076,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2079,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2082,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2083,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2084]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2065, 2066, 2068, 2069, 2070, 2071, 2074, 2076, 2079, 2082, 2083, 2084] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2065_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2065 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2065_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2066_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2066 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2066_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2068_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2068 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2068_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2069_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2069 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2069_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2070_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2070 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2070_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2071_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2071 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2071_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2074_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2074 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2074_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2076_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2076 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2076_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2079_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2079 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2079_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2082_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2082 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2082_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2083_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2083 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2083_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2084_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2084 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2084_sub
end ProofLab.Erdos1011N41
