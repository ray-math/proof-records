import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row303 : Erdos1011Row := ⟨[(67, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row306 : Erdos1011Row := ⟨[(26, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row310 : Erdos1011Row := ⟨[(67, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row325 : Erdos1011Row := ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row327 : Erdos1011Row := ⟨[(38, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row339 : Erdos1011Row := ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row340 : Erdos1011Row := ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row356 : Erdos1011Row := ⟨[(5, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row358 : Erdos1011Row := ⟨[(58, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row361 : Erdos1011Row := ⟨[(18, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row362 : Erdos1011Row := ⟨[(58, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row364 : Erdos1011Row := ⟨[(25, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row303,n41SharedConditionalS10A5L7R1013J405T2Kind0Row306,n41SharedConditionalS10A5L7R1013J405T2Kind0Row310,n41SharedConditionalS10A5L7R1013J405T2Kind0Row325,n41SharedConditionalS10A5L7R1013J405T2Kind0Row327,n41SharedConditionalS10A5L7R1013J405T2Kind0Row339,n41SharedConditionalS10A5L7R1013J405T2Kind0Row340,n41SharedConditionalS10A5L7R1013J405T2Kind0Row356,n41SharedConditionalS10A5L7R1013J405T2Kind0Row358,n41SharedConditionalS10A5L7R1013J405T2Kind0Row361,n41SharedConditionalS10A5L7R1013J405T2Kind0Row362,n41SharedConditionalS10A5L7R1013J405T2Kind0Row364]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [303, 306, 310, 325, 327, 339, 340, 356, 358, 361, 362, 364] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row303_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row303 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row303_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row306_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row306 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row306_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row310_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row310 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row310_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row325_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row325 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row325_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row327_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row327 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row327_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row339_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row339 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row339_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row340_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row340 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row340_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row356_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row356 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row356_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row358_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row358 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row358_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row361_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row361 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row361_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row362_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row362 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row362_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row364_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row364 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row364_sub
end ProofLab.Erdos1011N41
