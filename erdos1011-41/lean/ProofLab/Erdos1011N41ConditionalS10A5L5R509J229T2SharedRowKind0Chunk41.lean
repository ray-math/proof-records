import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1214 : Erdos1011Row := ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1217 : Erdos1011Row := ⟨[(59, (1 : Int)), (708, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1218 : Erdos1011Row := ⟨[(69, (1 : Int)), (708, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1222 : Erdos1011Row := ⟨[(9, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1224 : Erdos1011Row := ⟨[(59, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1225 : Erdos1011Row := ⟨[(69, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1227 : Erdos1011Row := ⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1228 : Erdos1011Row := ⟨[(16, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1231 : Erdos1011Row := ⟨[(59, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1232 : Erdos1011Row := ⟨[(69, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1238 : Erdos1011Row := ⟨[(59, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1239 : Erdos1011Row := ⟨[(69, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row1214,n41SharedConditionalS10A5L5R509J229T2Kind0Row1217,n41SharedConditionalS10A5L5R509J229T2Kind0Row1218,n41SharedConditionalS10A5L5R509J229T2Kind0Row1222,n41SharedConditionalS10A5L5R509J229T2Kind0Row1224,n41SharedConditionalS10A5L5R509J229T2Kind0Row1225,n41SharedConditionalS10A5L5R509J229T2Kind0Row1227,n41SharedConditionalS10A5L5R509J229T2Kind0Row1228,n41SharedConditionalS10A5L5R509J229T2Kind0Row1231,n41SharedConditionalS10A5L5R509J229T2Kind0Row1232,n41SharedConditionalS10A5L5R509J229T2Kind0Row1238,n41SharedConditionalS10A5L5R509J229T2Kind0Row1239]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [1214, 1217, 1218, 1222, 1224, 1225, 1227, 1228, 1231, 1232, 1238, 1239] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1214_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1214 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1214_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1217_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1217 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1217_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1218_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1218 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1218_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1222_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1222 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1222_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1224_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1224 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1224_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1225_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1225 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1225_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1227_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1227 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1227_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1228_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1228 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1228_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1231_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1231 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1231_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1232_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1232 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1232_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1238_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1238 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1238_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1239_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1239 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1239_sub
end ProofLab.Erdos1011N41
