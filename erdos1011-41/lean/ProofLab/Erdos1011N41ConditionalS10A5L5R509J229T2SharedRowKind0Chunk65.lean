import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1788 : Erdos1011Row := ⟨[(29, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1789 : Erdos1011Row := ⟨[(68, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1790 : Erdos1011Row := ⟨[(69, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1795 : Erdos1011Row := ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1796 : Erdos1011Row := ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1799 : Erdos1011Row := ⟨[(29, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1801 : Erdos1011Row := ⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1804 : Erdos1011Row := ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1807 : Erdos1011Row := ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1808 : Erdos1011Row := ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1811 : Erdos1011Row := ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1813 : Erdos1011Row := ⟨[(8, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row1788,n41SharedConditionalS10A5L5R509J229T2Kind0Row1789,n41SharedConditionalS10A5L5R509J229T2Kind0Row1790,n41SharedConditionalS10A5L5R509J229T2Kind0Row1795,n41SharedConditionalS10A5L5R509J229T2Kind0Row1796,n41SharedConditionalS10A5L5R509J229T2Kind0Row1799,n41SharedConditionalS10A5L5R509J229T2Kind0Row1801,n41SharedConditionalS10A5L5R509J229T2Kind0Row1804,n41SharedConditionalS10A5L5R509J229T2Kind0Row1807,n41SharedConditionalS10A5L5R509J229T2Kind0Row1808,n41SharedConditionalS10A5L5R509J229T2Kind0Row1811,n41SharedConditionalS10A5L5R509J229T2Kind0Row1813]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [1788, 1789, 1790, 1795, 1796, 1799, 1801, 1804, 1807, 1808, 1811, 1813] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1788_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1788 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1788_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1789_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1789 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1789_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1790_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1790 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1790_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1795_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1795 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1795_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1796_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1796 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1796_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1799_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1799 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1799_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1801_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1801 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1801_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1804_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1804 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1804_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1807_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1807 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1807_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1808_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1808 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1808_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1811_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1811 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1811_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1813_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1813 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1813_sub
end ProofLab.Erdos1011N41
