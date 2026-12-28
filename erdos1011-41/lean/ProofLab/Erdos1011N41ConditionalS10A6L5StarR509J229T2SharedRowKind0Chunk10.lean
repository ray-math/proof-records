import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row468 : Erdos1011Row := ⟨[(35, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row469 : Erdos1011Row := ⟨[(36, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row470 : Erdos1011Row := ⟨[(37, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row476 : Erdos1011Row := ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row477 : Erdos1011Row := ⟨[(16, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row478 : Erdos1011Row := ⟨[(17, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row486 : Erdos1011Row := ⟨[(45, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row487 : Erdos1011Row := ⟨[(46, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row488 : Erdos1011Row := ⟨[(47, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row494 : Erdos1011Row := ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row495 : Erdos1011Row := ⟨[(16, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row496 : Erdos1011Row := ⟨[(17, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row468,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row469,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row470,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row476,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row477,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row478,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row486,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row487,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row488,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row494,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row495,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row496]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [468, 469, 470, 476, 477, 478, 486, 487, 488, 494, 495, 496] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row468_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row468 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row468_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row469_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row469 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row469_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row470_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row470 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row470_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row476_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row476 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row476_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row477_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row477 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row477_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row478_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row478 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row478_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row486_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row486 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row486_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row487_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row487 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row487_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row488_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row488 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row488_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row494_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row494 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row494_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row495_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row495 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row495_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row496_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row496 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row496_sub
end ProofLab.Erdos1011N41
