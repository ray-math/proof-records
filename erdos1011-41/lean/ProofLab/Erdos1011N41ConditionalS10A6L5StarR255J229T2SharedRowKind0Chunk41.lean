import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1201 : Erdos1011Row := ⟨[(39, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1202 : Erdos1011Row := ⟨[(59, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1205 : Erdos1011Row := ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1207 : Erdos1011Row := ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1208 : Erdos1011Row := ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1209 : Erdos1011Row := ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1210 : Erdos1011Row := ⟨[(660, (1 : Int)), (45, (-1 : Int)), (49, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1211 : Erdos1011Row := ⟨[(45, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1212 : Erdos1011Row := ⟨[(49, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1213 : Erdos1011Row := ⟨[(59, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1215 : Erdos1011Row := ⟨[(14, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1216 : Erdos1011Row := ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1201,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1202,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1205,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1207,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1208,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1209,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1210,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1211,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1212,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1213,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1215,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1216]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1201, 1202, 1205, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1215, 1216] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1201_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1201 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1201_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1202_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1202 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1202_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1205_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1205 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1205_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1207_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1207 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1207_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1208_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1208 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1208_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1209_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1209 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1209_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1210_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1210 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1210_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1211_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1211 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1211_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1212_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1212 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1212_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1213_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1213 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1213_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1215_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1215 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1215_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1216_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1216 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1216_sub
end ProofLab.Erdos1011N41
