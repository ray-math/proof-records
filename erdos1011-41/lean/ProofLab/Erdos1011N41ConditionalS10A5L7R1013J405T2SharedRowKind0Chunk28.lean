import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row836 : Erdos1011Row := ⟨[(5, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row838 : Erdos1011Row := ⟨[(9, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row841 : Erdos1011Row := ⟨[(79, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row844 : Erdos1011Row := ⟨[(17, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row846 : Erdos1011Row := ⟨[(57, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row848 : Erdos1011Row := ⟨[(79, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row850 : Erdos1011Row := ⟨[(25, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row852 : Erdos1011Row := ⟨[(29, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row853 : Erdos1011Row := ⟨[(57, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row855 : Erdos1011Row := ⟨[(79, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row858 : Erdos1011Row := ⟨[(5, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row860 : Erdos1011Row := ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row836,n41SharedConditionalS10A5L7R1013J405T2Kind0Row838,n41SharedConditionalS10A5L7R1013J405T2Kind0Row841,n41SharedConditionalS10A5L7R1013J405T2Kind0Row844,n41SharedConditionalS10A5L7R1013J405T2Kind0Row846,n41SharedConditionalS10A5L7R1013J405T2Kind0Row848,n41SharedConditionalS10A5L7R1013J405T2Kind0Row850,n41SharedConditionalS10A5L7R1013J405T2Kind0Row852,n41SharedConditionalS10A5L7R1013J405T2Kind0Row853,n41SharedConditionalS10A5L7R1013J405T2Kind0Row855,n41SharedConditionalS10A5L7R1013J405T2Kind0Row858,n41SharedConditionalS10A5L7R1013J405T2Kind0Row860]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [836, 838, 841, 844, 846, 848, 850, 852, 853, 855, 858, 860] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row836_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row836 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row836_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row838_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row838 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row838_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row841_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row841 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row841_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row844_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row844 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row844_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row846_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row846 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row846_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row848_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row848 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row848_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row850_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row850 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row850_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row852_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row852 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row852_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row853_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row853 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row853_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row855_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row855 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row855_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row858_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row858 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row858_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row860_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row860 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row860_sub
end ProofLab.Erdos1011N41
