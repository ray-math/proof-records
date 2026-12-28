import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row474 : Erdos1011Row := ⟨[(3, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row478 : Erdos1011Row := ⟨[(35, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row479 : Erdos1011Row := ⟨[(36, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row480 : Erdos1011Row := ⟨[(37, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row486 : Erdos1011Row := ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row487 : Erdos1011Row := ⟨[(16, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row488 : Erdos1011Row := ⟨[(17, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row489 : Erdos1011Row := ⟨[(35, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row490 : Erdos1011Row := ⟨[(36, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row491 : Erdos1011Row := ⟨[(37, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row496 : Erdos1011Row := ⟨[(45, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row504 : Erdos1011Row := ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row474,n41SharedConditionalS10A5L5R255J229T2Kind0Row478,n41SharedConditionalS10A5L5R255J229T2Kind0Row479,n41SharedConditionalS10A5L5R255J229T2Kind0Row480,n41SharedConditionalS10A5L5R255J229T2Kind0Row486,n41SharedConditionalS10A5L5R255J229T2Kind0Row487,n41SharedConditionalS10A5L5R255J229T2Kind0Row488,n41SharedConditionalS10A5L5R255J229T2Kind0Row489,n41SharedConditionalS10A5L5R255J229T2Kind0Row490,n41SharedConditionalS10A5L5R255J229T2Kind0Row491,n41SharedConditionalS10A5L5R255J229T2Kind0Row496,n41SharedConditionalS10A5L5R255J229T2Kind0Row504]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [474, 478, 479, 480, 486, 487, 488, 489, 490, 491, 496, 504] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row474_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row474 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row474_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row478_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row478 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row478_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row479_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row479 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row479_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row480_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row480 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row480_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row486_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row486 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row486_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row487_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row487 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row487_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row488_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row488 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row488_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row489_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row489 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row489_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row490_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row490 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row490_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row491_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row491 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row491_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row496_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row496 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row496_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row504_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row504 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row504_sub
end ProofLab.Erdos1011N41
