import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row276 : Erdos1011Row := ⟨[(17, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row277 : Erdos1011Row := ⟨[(67, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row279 : Erdos1011Row := ⟨[(26, (1 : Int)), (296, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row281 : Erdos1011Row := ⟨[(67, (1 : Int)), (296, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row284 : Erdos1011Row := ⟨[(37, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row285 : Erdos1011Row := ⟨[(67, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row289 : Erdos1011Row := ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row291 : Erdos1011Row := ⟨[(37, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row292 : Erdos1011Row := ⟨[(67, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row296 : Erdos1011Row := ⟨[(67, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row298 : Erdos1011Row := ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row300 : Erdos1011Row := ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row276,n41SharedConditionalS10A5L7R1013J405T2Kind0Row277,n41SharedConditionalS10A5L7R1013J405T2Kind0Row279,n41SharedConditionalS10A5L7R1013J405T2Kind0Row281,n41SharedConditionalS10A5L7R1013J405T2Kind0Row284,n41SharedConditionalS10A5L7R1013J405T2Kind0Row285,n41SharedConditionalS10A5L7R1013J405T2Kind0Row289,n41SharedConditionalS10A5L7R1013J405T2Kind0Row291,n41SharedConditionalS10A5L7R1013J405T2Kind0Row292,n41SharedConditionalS10A5L7R1013J405T2Kind0Row296,n41SharedConditionalS10A5L7R1013J405T2Kind0Row298,n41SharedConditionalS10A5L7R1013J405T2Kind0Row300]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [276, 277, 279, 281, 284, 285, 289, 291, 292, 296, 298, 300] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row276_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row276 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row276_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row277_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row277 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row277_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row279_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row279 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row279_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row281_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row281 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row281_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row284_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row284 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row284_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row285_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row285 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row285_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row289_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row289 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row289_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row291_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row291 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row291_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row292_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row292 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row292_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row296_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row296 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row296_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row298_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row298 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row298_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row300_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row300 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row300_sub
end ProofLab.Erdos1011N41
