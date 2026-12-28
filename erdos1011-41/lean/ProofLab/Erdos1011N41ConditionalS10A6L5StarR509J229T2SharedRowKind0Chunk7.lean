import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row335 : Erdos1011Row := ⟨[(35, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row336 : Erdos1011Row := ⟨[(37, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row340 : Erdos1011Row := ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row341 : Erdos1011Row := ⟨[(17, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row346 : Erdos1011Row := ⟨[(45, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row347 : Erdos1011Row := ⟨[(47, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row351 : Erdos1011Row := ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row352 : Erdos1011Row := ⟨[(17, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row353 : Erdos1011Row := ⟨[(45, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row360 : Erdos1011Row := ⟨[(45, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row361 : Erdos1011Row := ⟨[(47, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row385 : Erdos1011Row := ⟨[(36, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row335,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row336,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row340,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row341,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row346,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row347,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row351,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row352,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row353,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row360,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row361,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row385]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [335, 336, 340, 341, 346, 347, 351, 352, 353, 360, 361, 385] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row335_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row335 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row335_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row336_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row336 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row336_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row340_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row340 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row340_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row341_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row341 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row341_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row346_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row346 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row346_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row347_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row347 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row347_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row351_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row351 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row351_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row352_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row352 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row352_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row353_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row353 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row353_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row360_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row360 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row360_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row361_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row361 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row361_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row385_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row385 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row385_sub
end ProofLab.Erdos1011N41
