import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row300 : Erdos1011Row := ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row303 : Erdos1011Row := ⟨[(67, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row306 : Erdos1011Row := ⟨[(26, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row310 : Erdos1011Row := ⟨[(67, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row325 : Erdos1011Row := ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row327 : Erdos1011Row := ⟨[(38, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row339 : Erdos1011Row := ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row340 : Erdos1011Row := ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row356 : Erdos1011Row := ⟨[(5, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row358 : Erdos1011Row := ⟨[(58, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row360 : Erdos1011Row := ⟨[(15, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row361 : Erdos1011Row := ⟨[(18, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row300,n41SharedConditionalS10A5L7R503J405T2Kind0Row303,n41SharedConditionalS10A5L7R503J405T2Kind0Row306,n41SharedConditionalS10A5L7R503J405T2Kind0Row310,n41SharedConditionalS10A5L7R503J405T2Kind0Row325,n41SharedConditionalS10A5L7R503J405T2Kind0Row327,n41SharedConditionalS10A5L7R503J405T2Kind0Row339,n41SharedConditionalS10A5L7R503J405T2Kind0Row340,n41SharedConditionalS10A5L7R503J405T2Kind0Row356,n41SharedConditionalS10A5L7R503J405T2Kind0Row358,n41SharedConditionalS10A5L7R503J405T2Kind0Row360,n41SharedConditionalS10A5L7R503J405T2Kind0Row361]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [300, 303, 306, 310, 325, 327, 339, 340, 356, 358, 360, 361] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row300_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row300 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row300_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row303_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row303 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row303_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row306_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row306 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row306_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row310_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row310 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row310_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row325_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row325 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row325_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row327_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row327 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row327_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row339_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row339 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row339_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row340_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row340 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row340_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row356_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row356 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row356_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row358_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row358 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row358_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row360_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row360 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row360_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row361_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row361 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row361_sub
end ProofLab.Erdos1011N41
