import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2209 : Erdos1011Row := ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2212 : Erdos1011Row := ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2213 : Erdos1011Row := ⟨[(38, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2214 : Erdos1011Row := ⟨[(39, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2215 : Erdos1011Row := ⟨[(78, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2216 : Erdos1011Row := ⟨[(79, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2219 : Erdos1011Row := ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2220 : Erdos1011Row := ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2221 : Erdos1011Row := ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2222 : Erdos1011Row := ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2223 : Erdos1011Row := ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2226 : Erdos1011Row := ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2209,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2212,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2213,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2214,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2215,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2216,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2219,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2220,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2221,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2222,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2223,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2226]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2209, 2212, 2213, 2214, 2215, 2216, 2219, 2220, 2221, 2222, 2223, 2226] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2209_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2209 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2209_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2212_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2212 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2212_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2213_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2213 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2213_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2214_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2214 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2214_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2215_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2215 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2215_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2216_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2216 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2216_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2219_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2219 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2219_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2220_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2220 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2220_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2221_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2221 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2221_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2222_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2222 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2222_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2223_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2223 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2223_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2226_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2226 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk88_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2226_sub
end ProofLab.Erdos1011N41
