import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1503 : Erdos1011Row := ⟨[(45, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1504 : Erdos1011Row := ⟨[(47, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1505 : Erdos1011Row := ⟨[(49, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1514 : Erdos1011Row := ⟨[(45, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1516 : Erdos1011Row := ⟨[(49, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1533 : Erdos1011Row := ⟨[(17, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1557 : Erdos1011Row := ⟨[(36, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1558 : Erdos1011Row := ⟨[(37, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1559 : Erdos1011Row := ⟨[(39, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1564 : Erdos1011Row := ⟨[(3, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1568 : Erdos1011Row := ⟨[(36, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1569 : Erdos1011Row := ⟨[(37, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1503,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1504,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1505,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1514,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1516,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1533,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1557,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1558,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1559,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1564,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1568,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1569]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [1503, 1504, 1505, 1514, 1516, 1533, 1557, 1558, 1559, 1564, 1568, 1569] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1503_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1503 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1503_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1504_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1504 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1504_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1505_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1505 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1505_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1514_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1514 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1514_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1516_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1516 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1516_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1533_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1533 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1533_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1557_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1557 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1557_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1558_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1558 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1558_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1559_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1559 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1559_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1564_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1564 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1564_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1568_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1568 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1568_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1569_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1569 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1569_sub
end ProofLab.Erdos1011N41
