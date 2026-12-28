import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row366 : Erdos1011Row := ⟨[(58, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row369 : Erdos1011Row := ⟨[(5, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row371 : Erdos1011Row := ⟨[(25, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row373 : Erdos1011Row := ⟨[(58, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row376 : Erdos1011Row := ⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row377 : Erdos1011Row := ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row379 : Erdos1011Row := ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row380 : Erdos1011Row := ⟨[(5, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row383 : Erdos1011Row := ⟨[(38, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row384 : Erdos1011Row := ⟨[(58, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row388 : Erdos1011Row := ⟨[(18, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row390 : Erdos1011Row := ⟨[(38, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row366,n41SharedConditionalS10A5L7R1013J405T2Kind0Row369,n41SharedConditionalS10A5L7R1013J405T2Kind0Row371,n41SharedConditionalS10A5L7R1013J405T2Kind0Row373,n41SharedConditionalS10A5L7R1013J405T2Kind0Row376,n41SharedConditionalS10A5L7R1013J405T2Kind0Row377,n41SharedConditionalS10A5L7R1013J405T2Kind0Row379,n41SharedConditionalS10A5L7R1013J405T2Kind0Row380,n41SharedConditionalS10A5L7R1013J405T2Kind0Row383,n41SharedConditionalS10A5L7R1013J405T2Kind0Row384,n41SharedConditionalS10A5L7R1013J405T2Kind0Row388,n41SharedConditionalS10A5L7R1013J405T2Kind0Row390]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [366, 369, 371, 373, 376, 377, 379, 380, 383, 384, 388, 390] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row366_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row366 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row366_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row369_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row369 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row369_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row371_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row371 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row371_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row373_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row373 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row373_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row376_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row376 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row376_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row377_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row377 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row377_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row379_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row379 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row379_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row380_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row380 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row380_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row383_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row383 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row383_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row384_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row384 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row384_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row388_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row388 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row388_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row390_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row390 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row390_sub
end ProofLab.Erdos1011N41
