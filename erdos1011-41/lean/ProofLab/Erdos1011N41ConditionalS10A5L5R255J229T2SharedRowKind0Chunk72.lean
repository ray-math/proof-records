import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2044 : Erdos1011Row := ⟨[(79, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2049 : Erdos1011Row := ⟨[(28, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2050 : Erdos1011Row := ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2052 : Erdos1011Row := ⟨[(58, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2053 : Erdos1011Row := ⟨[(59, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2054 : Erdos1011Row := ⟨[(78, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2055 : Erdos1011Row := ⟨[(79, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2058 : Erdos1011Row := ⟨[(35, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2059 : Erdos1011Row := ⟨[(37, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2063 : Erdos1011Row := ⟨[(58, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2064 : Erdos1011Row := ⟨[(59, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2065 : Erdos1011Row := ⟨[(78, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row2044,n41SharedConditionalS10A5L5R255J229T2Kind0Row2049,n41SharedConditionalS10A5L5R255J229T2Kind0Row2050,n41SharedConditionalS10A5L5R255J229T2Kind0Row2052,n41SharedConditionalS10A5L5R255J229T2Kind0Row2053,n41SharedConditionalS10A5L5R255J229T2Kind0Row2054,n41SharedConditionalS10A5L5R255J229T2Kind0Row2055,n41SharedConditionalS10A5L5R255J229T2Kind0Row2058,n41SharedConditionalS10A5L5R255J229T2Kind0Row2059,n41SharedConditionalS10A5L5R255J229T2Kind0Row2063,n41SharedConditionalS10A5L5R255J229T2Kind0Row2064,n41SharedConditionalS10A5L5R255J229T2Kind0Row2065]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [2044, 2049, 2050, 2052, 2053, 2054, 2055, 2058, 2059, 2063, 2064, 2065] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2044_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2044 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2044_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2049_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2049 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2049_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2050_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2050 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2050_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2052_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2052 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2052_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2053_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2053 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2053_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2054_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2054 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2054_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2055_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2055 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2055_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2058_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2058 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2058_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2059_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2059 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2059_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2063_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2063 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2063_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2064_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2064 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2064_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2065_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2065 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2065_sub
end ProofLab.Erdos1011N41
