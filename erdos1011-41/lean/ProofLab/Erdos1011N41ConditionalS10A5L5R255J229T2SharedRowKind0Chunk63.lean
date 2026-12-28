import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1808 : Erdos1011Row := ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1811 : Erdos1011Row := ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1813 : Erdos1011Row := ⟨[(8, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1814 : Erdos1011Row := ⟨[(9, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1815 : Erdos1011Row := ⟨[(36, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1819 : Erdos1011Row := ⟨[(69, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1823 : Erdos1011Row := ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1826 : Erdos1011Row := ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1829 : Erdos1011Row := ⟨[(68, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1830 : Erdos1011Row := ⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1833 : Erdos1011Row := ⟨[(46, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1836 : Erdos1011Row := ⟨[(68, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1808,n41SharedConditionalS10A5L5R255J229T2Kind0Row1811,n41SharedConditionalS10A5L5R255J229T2Kind0Row1813,n41SharedConditionalS10A5L5R255J229T2Kind0Row1814,n41SharedConditionalS10A5L5R255J229T2Kind0Row1815,n41SharedConditionalS10A5L5R255J229T2Kind0Row1819,n41SharedConditionalS10A5L5R255J229T2Kind0Row1823,n41SharedConditionalS10A5L5R255J229T2Kind0Row1826,n41SharedConditionalS10A5L5R255J229T2Kind0Row1829,n41SharedConditionalS10A5L5R255J229T2Kind0Row1830,n41SharedConditionalS10A5L5R255J229T2Kind0Row1833,n41SharedConditionalS10A5L5R255J229T2Kind0Row1836]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1808, 1811, 1813, 1814, 1815, 1819, 1823, 1826, 1829, 1830, 1833, 1836] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1808_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1808 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1808_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1811_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1811 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1811_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1813_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1813 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1813_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1814_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1814 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1814_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1815_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1815 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1815_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1819_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1819 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1819_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1823_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1823 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1823_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1826_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1826 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1826_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1829_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1829 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1829_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1830_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1830 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1830_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1833_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1833 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1833_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1836_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1836 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1836_sub
end ProofLab.Erdos1011N41
