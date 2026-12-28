import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1598 : Erdos1011Row := ⟨[(47, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1599 : Erdos1011Row := ⟨[(49, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1608 : Erdos1011Row := ⟨[(46, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1610 : Erdos1011Row := ⟨[(49, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1633 : Erdos1011Row := ⟨[(15, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1659 : Erdos1011Row := ⟨[(9, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1663 : Erdos1011Row := ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1672 : Erdos1011Row := ⟨[(36, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1673 : Erdos1011Row := ⟨[(37, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1674 : Erdos1011Row := ⟨[(39, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1682 : Erdos1011Row := ⟨[(3, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1687 : Erdos1011Row := ⟨[(35, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1598,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1599,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1608,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1610,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1633,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1659,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1663,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1672,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1673,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1674,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1682,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1687]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [1598, 1599, 1608, 1610, 1633, 1659, 1663, 1672, 1673, 1674, 1682, 1687] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1598_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1598 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1598_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1599_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1599 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1599_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1608_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1608 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1608_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1610_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1610 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1610_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1633_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1633 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1633_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1659_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1659 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1659_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1663_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1663 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1663_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1672_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1672 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1672_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1673_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1673 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1673_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1674_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1674 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1674_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1682_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1682 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1682_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1687_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1687 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1687_sub
end ProofLab.Erdos1011N41
