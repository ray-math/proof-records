import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row83 : Erdos1011Row := ⟨[(27, (1 : Int)), (29, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row85 : Erdos1011Row := ⟨[(35, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row87 : Erdos1011Row := ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row88 : Erdos1011Row := ⟨[(38, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row89 : Erdos1011Row := ⟨[(39, (1 : Int)), (49, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row94 : Erdos1011Row := ⟨[(36, (1 : Int)), (37, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row95 : Erdos1011Row := ⟨[(36, (1 : Int)), (38, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row98 : Erdos1011Row := ⟨[(37, (1 : Int)), (39, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row99 : Erdos1011Row := ⟨[(38, (1 : Int)), (39, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row100 : Erdos1011Row := ⟨[(46, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row103 : Erdos1011Row := ⟨[(49, (1 : Int)), (59, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row109 : Erdos1011Row := ⟨[(48, (1 : Int)), (49, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row83,n41SharedConditionalS10A5L7R1013J405T2Kind0Row85,n41SharedConditionalS10A5L7R1013J405T2Kind0Row87,n41SharedConditionalS10A5L7R1013J405T2Kind0Row88,n41SharedConditionalS10A5L7R1013J405T2Kind0Row89,n41SharedConditionalS10A5L7R1013J405T2Kind0Row94,n41SharedConditionalS10A5L7R1013J405T2Kind0Row95,n41SharedConditionalS10A5L7R1013J405T2Kind0Row98,n41SharedConditionalS10A5L7R1013J405T2Kind0Row99,n41SharedConditionalS10A5L7R1013J405T2Kind0Row100,n41SharedConditionalS10A5L7R1013J405T2Kind0Row103,n41SharedConditionalS10A5L7R1013J405T2Kind0Row109]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [83, 85, 87, 88, 89, 94, 95, 98, 99, 100, 103, 109] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row83_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row83 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row83_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row85_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row85 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row85_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row87_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row87 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row87_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row88_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row88 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row88_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row89_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row89 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row89_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row94_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row94 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row94_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row95_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row95 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row95_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row98_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row98 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row98_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row99_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row99 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row99_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row100_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row100 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row100_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row103_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row103 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row103_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row109_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row109 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row109_sub
end ProofLab.Erdos1011N41
