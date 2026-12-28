import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row332 : Erdos1011Row := ⟨[(35, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row333 : Erdos1011Row := ⟨[(37, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row336 : Erdos1011Row := ⟨[(45, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row337 : Erdos1011Row := ⟨[(47, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row340 : Erdos1011Row := ⟨[(14, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row341 : Erdos1011Row := ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row342 : Erdos1011Row := ⟨[(17, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row343 : Erdos1011Row := ⟨[(45, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row344 : Erdos1011Row := ⟨[(47, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row350 : Erdos1011Row := ⟨[(45, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row351 : Erdos1011Row := ⟨[(47, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row360 : Erdos1011Row := ⟨[(16, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row332,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row333,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row336,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row337,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row340,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row341,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row342,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row343,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row344,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row350,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row351,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row360]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [332, 333, 336, 337, 340, 341, 342, 343, 344, 350, 351, 360] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row332_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row332 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row332_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row333_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row333 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row333_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row336_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row336 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row336_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row337_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row337 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row337_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row340_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row340 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row340_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row341_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row341 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row341_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row342_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row342 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row342_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row343_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row343 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row343_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row344_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row344 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row344_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row350_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row350 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row350_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row351_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row351 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row351_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row360_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row360 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row360_sub
end ProofLab.Erdos1011N41
