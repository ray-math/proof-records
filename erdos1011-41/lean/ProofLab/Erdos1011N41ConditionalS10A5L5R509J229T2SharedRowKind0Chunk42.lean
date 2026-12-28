import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1244 : Erdos1011Row := ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1247 : Erdos1011Row := ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1249 : Erdos1011Row := ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1250 : Erdos1011Row := ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1252 : Erdos1011Row := ⟨[(35, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1253 : Erdos1011Row := ⟨[(36, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1256 : Erdos1011Row := ⟨[(59, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1257 : Erdos1011Row := ⟨[(69, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1259 : Erdos1011Row := ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1263 : Erdos1011Row := ⟨[(35, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1264 : Erdos1011Row := ⟨[(36, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1267 : Erdos1011Row := ⟨[(59, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row1244,n41SharedConditionalS10A5L5R509J229T2Kind0Row1247,n41SharedConditionalS10A5L5R509J229T2Kind0Row1249,n41SharedConditionalS10A5L5R509J229T2Kind0Row1250,n41SharedConditionalS10A5L5R509J229T2Kind0Row1252,n41SharedConditionalS10A5L5R509J229T2Kind0Row1253,n41SharedConditionalS10A5L5R509J229T2Kind0Row1256,n41SharedConditionalS10A5L5R509J229T2Kind0Row1257,n41SharedConditionalS10A5L5R509J229T2Kind0Row1259,n41SharedConditionalS10A5L5R509J229T2Kind0Row1263,n41SharedConditionalS10A5L5R509J229T2Kind0Row1264,n41SharedConditionalS10A5L5R509J229T2Kind0Row1267]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [1244, 1247, 1249, 1250, 1252, 1253, 1256, 1257, 1259, 1263, 1264, 1267] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1244_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1244 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1244_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1247_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1247 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1247_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1249_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1249 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1249_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1250_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1250 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1250_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1252_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1252 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1252_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1253_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1253 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1253_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1256_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1256 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1256_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1257_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1257 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1257_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1259_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1259 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1259_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1263_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1263 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1263_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1264_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1264 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1264_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1267_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1267 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1267_sub
end ProofLab.Erdos1011N41
