import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1235 : Erdos1011Row := ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1236 : Erdos1011Row := ⟨[(19, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1237 : Erdos1011Row := ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1241 : Erdos1011Row := ⟨[(69, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1245 : Erdos1011Row := ⟨[(9, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1247 : Erdos1011Row := ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1248 : Erdos1011Row := ⟨[(69, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1249 : Erdos1011Row := ⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1250 : Erdos1011Row := ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1251 : Erdos1011Row := ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1252 : Erdos1011Row := ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1254 : Erdos1011Row := ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1235,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1236,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1237,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1241,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1245,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1247,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1248,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1249,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1250,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1251,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1252,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1254]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1235, 1236, 1237, 1241, 1245, 1247, 1248, 1249, 1250, 1251, 1252, 1254] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1235_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1235 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1235_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1236_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1236 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1236_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1237_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1237 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1237_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1241_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1241 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1241_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1245_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1245 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1245_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1247_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1247 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1247_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1248_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1248 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1248_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1249_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1249 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1249_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1250_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1250 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1250_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1251_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1251 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1251_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1252_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1252 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1252_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1254_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1254 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1254_sub
end ProofLab.Erdos1011N41
