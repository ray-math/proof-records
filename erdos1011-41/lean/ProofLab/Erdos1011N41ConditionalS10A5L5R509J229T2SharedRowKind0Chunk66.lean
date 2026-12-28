import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1814 : Erdos1011Row := ⟨[(9, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1815 : Erdos1011Row := ⟨[(36, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1818 : Erdos1011Row := ⟨[(68, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1819 : Erdos1011Row := ⟨[(69, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1823 : Erdos1011Row := ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1826 : Erdos1011Row := ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1829 : Erdos1011Row := ⟨[(68, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1830 : Erdos1011Row := ⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1833 : Erdos1011Row := ⟨[(46, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1834 : Erdos1011Row := ⟨[(48, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1836 : Erdos1011Row := ⟨[(68, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1837 : Erdos1011Row := ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row1814,n41SharedConditionalS10A5L5R509J229T2Kind0Row1815,n41SharedConditionalS10A5L5R509J229T2Kind0Row1818,n41SharedConditionalS10A5L5R509J229T2Kind0Row1819,n41SharedConditionalS10A5L5R509J229T2Kind0Row1823,n41SharedConditionalS10A5L5R509J229T2Kind0Row1826,n41SharedConditionalS10A5L5R509J229T2Kind0Row1829,n41SharedConditionalS10A5L5R509J229T2Kind0Row1830,n41SharedConditionalS10A5L5R509J229T2Kind0Row1833,n41SharedConditionalS10A5L5R509J229T2Kind0Row1834,n41SharedConditionalS10A5L5R509J229T2Kind0Row1836,n41SharedConditionalS10A5L5R509J229T2Kind0Row1837]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [1814, 1815, 1818, 1819, 1823, 1826, 1829, 1830, 1833, 1834, 1836, 1837] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1814_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1814 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1814_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1815_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1815 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1815_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1818_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1818 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1818_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1819_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1819 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1819_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1823_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1823 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1823_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1826_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1826 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1826_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1829_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1829 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1829_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1830_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1830 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1830_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1833_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1833 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1833_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1834_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1834 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1834_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1836_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1836 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1836_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1837_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1837 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1837_sub
end ProofLab.Erdos1011N41
