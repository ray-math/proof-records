import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row339 : Erdos1011Row := ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row342 : Erdos1011Row := ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row345 : Erdos1011Row := ⟨[(35, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row346 : Erdos1011Row := ⟨[(37, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row350 : Erdos1011Row := ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row351 : Erdos1011Row := ⟨[(17, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row352 : Erdos1011Row := ⟨[(35, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row353 : Erdos1011Row := ⟨[(37, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row356 : Erdos1011Row := ⟨[(45, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row360 : Erdos1011Row := ⟨[(14, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row361 : Erdos1011Row := ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row362 : Erdos1011Row := ⟨[(17, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row339,n41SharedConditionalS10A5L5R255J229T2Kind0Row342,n41SharedConditionalS10A5L5R255J229T2Kind0Row345,n41SharedConditionalS10A5L5R255J229T2Kind0Row346,n41SharedConditionalS10A5L5R255J229T2Kind0Row350,n41SharedConditionalS10A5L5R255J229T2Kind0Row351,n41SharedConditionalS10A5L5R255J229T2Kind0Row352,n41SharedConditionalS10A5L5R255J229T2Kind0Row353,n41SharedConditionalS10A5L5R255J229T2Kind0Row356,n41SharedConditionalS10A5L5R255J229T2Kind0Row360,n41SharedConditionalS10A5L5R255J229T2Kind0Row361,n41SharedConditionalS10A5L5R255J229T2Kind0Row362]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [339, 342, 345, 346, 350, 351, 352, 353, 356, 360, 361, 362] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row339_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row339 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row339_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row342_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row342 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row342_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row345_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row345 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row345_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row346_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row346 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row346_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row350_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row350 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row350_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row351_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row351 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row351_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row352_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row352 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row352_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row353_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row353 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row353_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row356_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row356 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row356_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row360_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row360 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row360_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row361_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row361 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row361_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row362_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row362 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row362_sub
end ProofLab.Erdos1011N41
