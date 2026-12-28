import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1661 : Erdos1011Row := ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1662 : Erdos1011Row := ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1663 : Erdos1011Row := ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1664 : Erdos1011Row := ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1665 : Erdos1011Row := ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1668 : Erdos1011Row := ⟨[(28, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1669 : Erdos1011Row := ⟨[(29, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1673 : Erdos1011Row := ⟨[(900, (1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1674 : Erdos1011Row := ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1675 : Erdos1011Row := ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1676 : Erdos1011Row := ⟨[(89, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1679 : Erdos1011Row := ⟨[(8, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1661,n41SharedConditionalS10A5L5R255J229T2Kind0Row1662,n41SharedConditionalS10A5L5R255J229T2Kind0Row1663,n41SharedConditionalS10A5L5R255J229T2Kind0Row1664,n41SharedConditionalS10A5L5R255J229T2Kind0Row1665,n41SharedConditionalS10A5L5R255J229T2Kind0Row1668,n41SharedConditionalS10A5L5R255J229T2Kind0Row1669,n41SharedConditionalS10A5L5R255J229T2Kind0Row1673,n41SharedConditionalS10A5L5R255J229T2Kind0Row1674,n41SharedConditionalS10A5L5R255J229T2Kind0Row1675,n41SharedConditionalS10A5L5R255J229T2Kind0Row1676,n41SharedConditionalS10A5L5R255J229T2Kind0Row1679]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1661, 1662, 1663, 1664, 1665, 1668, 1669, 1673, 1674, 1675, 1676, 1679] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1661_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1661 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1661_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1662_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1662 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1662_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1663_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1663 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1663_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1664_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1664 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1664_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1665_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1665 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1665_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1668_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1668 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1668_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1669_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1669 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1669_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1673_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1673 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1673_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1674_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1674 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1674_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1675_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1675 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1675_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1676_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1676 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1676_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1679_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1679 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1679_sub
end ProofLab.Erdos1011N41
