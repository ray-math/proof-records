import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row835 : Erdos1011Row := ⟨[(57, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row836 : Erdos1011Row := ⟨[(59, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row840 : Erdos1011Row := ⟨[(17, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row842 : Erdos1011Row := ⟨[(57, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row843 : Erdos1011Row := ⟨[(59, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row846 : Erdos1011Row := ⟨[(25, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row849 : Erdos1011Row := ⟨[(57, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row850 : Erdos1011Row := ⟨[(59, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row854 : Erdos1011Row := ⟨[(5, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row857 : Erdos1011Row := ⟨[(25, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row860 : Erdos1011Row := ⟨[(57, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row861 : Erdos1011Row := ⟨[(59, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row835,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row836,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row840,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row842,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row843,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row846,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row849,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row850,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row854,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row857,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row860,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row861]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [835, 836, 840, 842, 843, 846, 849, 850, 854, 857, 860, 861] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row835_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row835 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row835_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row836_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row836 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row836_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row840_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row840 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row840_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row842_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row842 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row842_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row843_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row843 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row843_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row846_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row846 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row846_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row849_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row849 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row849_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row850_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row850 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row850_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row854_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row854 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row854_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row857_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row857 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row857_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row860_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row860 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row860_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row861_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row861 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row861_sub
end ProofLab.Erdos1011N41
