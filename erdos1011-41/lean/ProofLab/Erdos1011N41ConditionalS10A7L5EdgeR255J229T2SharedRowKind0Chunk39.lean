import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1779 : Erdos1011Row := ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1780 : Erdos1011Row := ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1782 : Erdos1011Row := ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1785 : Erdos1011Row := ⟨[(38, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1786 : Erdos1011Row := ⟨[(39, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1788 : Erdos1011Row := ⟨[(878, (1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1789 : Erdos1011Row := ⟨[(13, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1790 : Erdos1011Row := ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1791 : Erdos1011Row := ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1792 : Erdos1011Row := ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1793 : Erdos1011Row := ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1794 : Erdos1011Row := ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1779,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1780,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1782,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1785,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1786,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1788,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1789,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1790,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1791,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1792,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1793,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1794]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [1779, 1780, 1782, 1785, 1786, 1788, 1789, 1790, 1791, 1792, 1793, 1794] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1779_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1779 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1779_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1780_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1780 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1780_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1782_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1782 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1782_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1785_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1785 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1785_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1786_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1786 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1786_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1788_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1788 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1788_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1789_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1789 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1789_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1790_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1790 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1790_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1791_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1791 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1791_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1792_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1792 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1792_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1793_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1793 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1793_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1794_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1794 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1794_sub
end ProofLab.Erdos1011N41
