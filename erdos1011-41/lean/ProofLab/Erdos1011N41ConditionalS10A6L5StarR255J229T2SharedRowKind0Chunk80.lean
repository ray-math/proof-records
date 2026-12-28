import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2044 : Erdos1011Row := ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2046 : Erdos1011Row := ⟨[(58, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2047 : Erdos1011Row := ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2048 : Erdos1011Row := ⟨[(68, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2049 : Erdos1011Row := ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2055 : Erdos1011Row := ⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2056 : Erdos1011Row := ⟨[(9, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2059 : Erdos1011Row := ⟨[(28, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2060 : Erdos1011Row := ⟨[(29, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2062 : Erdos1011Row := ⟨[(58, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2063 : Erdos1011Row := ⟨[(59, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2064 : Erdos1011Row := ⟨[(68, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2044,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2046,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2047,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2048,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2049,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2055,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2056,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2059,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2060,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2062,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2063,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2064]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2044, 2046, 2047, 2048, 2049, 2055, 2056, 2059, 2060, 2062, 2063, 2064] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2044_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2044 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2044_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2046_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2046 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2046_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2047_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2047 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2047_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2048_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2048 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2048_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2049_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2049 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2049_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2055_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2055 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2055_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2056_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2056 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2056_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2059_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2059 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2059_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2060_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2060 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2060_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2062_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2062 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2062_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2063_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2063 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2063_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2064_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2064 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2064_sub
end ProofLab.Erdos1011N41
