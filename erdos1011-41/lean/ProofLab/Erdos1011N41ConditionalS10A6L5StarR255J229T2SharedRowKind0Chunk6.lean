import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row217 : Erdos1011Row := ⟨[(46, (1 : Int)), (184, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row225 : Erdos1011Row := ⟨[(15, (1 : Int)), (198, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row226 : Erdos1011Row := ⟨[(16, (1 : Int)), (198, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row240 : Erdos1011Row := ⟨[(35, (1 : Int)), (204, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row241 : Erdos1011Row := ⟨[(36, (1 : Int)), (204, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row244 : Erdos1011Row := ⟨[(3, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row247 : Erdos1011Row := ⟨[(35, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row248 : Erdos1011Row := ⟨[(36, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row252 : Erdos1011Row := ⟨[(15, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row253 : Erdos1011Row := ⟨[(16, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row254 : Erdos1011Row := ⟨[(35, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row255 : Erdos1011Row := ⟨[(36, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row217,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row225,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row226,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row240,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row241,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row244,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row247,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row248,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row252,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row253,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row254,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row255]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [217, 225, 226, 240, 241, 244, 247, 248, 252, 253, 254, 255] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row217_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row217 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row217_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row225_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row225 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row225_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row226_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row226 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row226_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row240_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row240 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row240_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row241_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row241 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row241_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row244_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row244 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row244_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row247_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row247 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row247_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row248_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row248 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row248_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row252_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row252 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row252_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row253_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row253 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row253_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row254_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row254 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row254_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row255_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row255 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row255_sub
end ProofLab.Erdos1011N41
