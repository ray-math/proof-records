import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1787 : Erdos1011Row := ⟨[(28, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1788 : Erdos1011Row := ⟨[(29, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1789 : Erdos1011Row := ⟨[(68, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1790 : Erdos1011Row := ⟨[(69, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1795 : Erdos1011Row := ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1796 : Erdos1011Row := ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1798 : Erdos1011Row := ⟨[(28, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1799 : Erdos1011Row := ⟨[(29, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1800 : Erdos1011Row := ⟨[(68, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1801 : Erdos1011Row := ⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1804 : Erdos1011Row := ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1807 : Erdos1011Row := ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1787,n41SharedConditionalS10A5L5R255J229T2Kind0Row1788,n41SharedConditionalS10A5L5R255J229T2Kind0Row1789,n41SharedConditionalS10A5L5R255J229T2Kind0Row1790,n41SharedConditionalS10A5L5R255J229T2Kind0Row1795,n41SharedConditionalS10A5L5R255J229T2Kind0Row1796,n41SharedConditionalS10A5L5R255J229T2Kind0Row1798,n41SharedConditionalS10A5L5R255J229T2Kind0Row1799,n41SharedConditionalS10A5L5R255J229T2Kind0Row1800,n41SharedConditionalS10A5L5R255J229T2Kind0Row1801,n41SharedConditionalS10A5L5R255J229T2Kind0Row1804,n41SharedConditionalS10A5L5R255J229T2Kind0Row1807]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1787, 1788, 1789, 1790, 1795, 1796, 1798, 1799, 1800, 1801, 1804, 1807] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1787_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1787 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1787_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1788_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1788 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1788_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1789_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1789 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1789_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1790_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1790 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1790_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1795_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1795 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1795_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1796_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1796 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1796_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1798_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1798 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1798_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1799_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1799 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1799_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1800_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1800 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1800_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1801_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1801 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1801_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1804_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1804 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1804_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1807_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1807 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1807_sub
end ProofLab.Erdos1011N41
