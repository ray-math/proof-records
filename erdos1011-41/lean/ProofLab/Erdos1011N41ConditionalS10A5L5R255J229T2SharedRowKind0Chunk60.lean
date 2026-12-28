import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1735 : Erdos1011Row := ⟨[(58, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1736 : Erdos1011Row := ⟨[(59, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1739 : Erdos1011Row := ⟨[(45, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1742 : Erdos1011Row := ⟨[(58, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1743 : Erdos1011Row := ⟨[(59, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1747 : Erdos1011Row := ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1750 : Erdos1011Row := ⟨[(45, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1753 : Erdos1011Row := ⟨[(58, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1754 : Erdos1011Row := ⟨[(59, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1759 : Erdos1011Row := ⟨[(28, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1760 : Erdos1011Row := ⟨[(29, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1761 : Erdos1011Row := ⟨[(45, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1735,n41SharedConditionalS10A5L5R255J229T2Kind0Row1736,n41SharedConditionalS10A5L5R255J229T2Kind0Row1739,n41SharedConditionalS10A5L5R255J229T2Kind0Row1742,n41SharedConditionalS10A5L5R255J229T2Kind0Row1743,n41SharedConditionalS10A5L5R255J229T2Kind0Row1747,n41SharedConditionalS10A5L5R255J229T2Kind0Row1750,n41SharedConditionalS10A5L5R255J229T2Kind0Row1753,n41SharedConditionalS10A5L5R255J229T2Kind0Row1754,n41SharedConditionalS10A5L5R255J229T2Kind0Row1759,n41SharedConditionalS10A5L5R255J229T2Kind0Row1760,n41SharedConditionalS10A5L5R255J229T2Kind0Row1761]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1735, 1736, 1739, 1742, 1743, 1747, 1750, 1753, 1754, 1759, 1760, 1761] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1735_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1735 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1735_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1736_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1736 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1736_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1739_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1739 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1739_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1742_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1742 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1742_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1743_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1743 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1743_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1747_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1747 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1747_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1750_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1750 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1750_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1753_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1753 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1753_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1754_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1754 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1754_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1759_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1759 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1759_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1760_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1760 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1760_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1761_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1761 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1761_sub
end ProofLab.Erdos1011N41
