import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1193 : Erdos1011Row := ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1194 : Erdos1011Row := ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1195 : Erdos1011Row := ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1197 : Erdos1011Row := ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1200 : Erdos1011Row := ⟨[(35, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1205 : Erdos1011Row := ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1207 : Erdos1011Row := ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1208 : Erdos1011Row := ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1210 : Erdos1011Row := ⟨[(660, (1 : Int)), (45, (-1 : Int)), (49, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1211 : Erdos1011Row := ⟨[(45, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1212 : Erdos1011Row := ⟨[(49, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1216 : Erdos1011Row := ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1193,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1194,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1195,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1197,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1200,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1205,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1207,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1208,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1210,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1211,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1212,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1216]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [1193, 1194, 1195, 1197, 1200, 1205, 1207, 1208, 1210, 1211, 1212, 1216] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1193_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1193 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1193_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1194_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1194 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1194_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1195_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1195 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1195_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1197_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1197 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1197_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1200_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1200 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1200_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1205_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1205 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1205_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1207_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1207 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1207_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1208_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1208 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1208_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1210_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1210 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1210_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1211_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1211 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1211_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1212_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1212 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1212_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1216_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1216 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1216_sub
end ProofLab.Erdos1011N41
