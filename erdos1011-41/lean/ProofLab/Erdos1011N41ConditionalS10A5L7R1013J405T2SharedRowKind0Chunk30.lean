import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row891 : Erdos1011Row := ⟨[(37, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row893 : Erdos1011Row := ⟨[(57, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row895 : Erdos1011Row := ⟨[(79, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row896 : Erdos1011Row := ⟨[(804, (1 : Int)), (67, (-1 : Int)), (69, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row897 : Erdos1011Row := ⟨[(67, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row898 : Erdos1011Row := ⟨[(69, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row899 : Erdos1011Row := ⟨[(79, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row902 : Erdos1011Row := ⟨[(17, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row904 : Erdos1011Row := ⟨[(67, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row905 : Erdos1011Row := ⟨[(69, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row906 : Erdos1011Row := ⟨[(79, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row908 : Erdos1011Row := ⟨[(26, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row891,n41SharedConditionalS10A5L7R1013J405T2Kind0Row893,n41SharedConditionalS10A5L7R1013J405T2Kind0Row895,n41SharedConditionalS10A5L7R1013J405T2Kind0Row896,n41SharedConditionalS10A5L7R1013J405T2Kind0Row897,n41SharedConditionalS10A5L7R1013J405T2Kind0Row898,n41SharedConditionalS10A5L7R1013J405T2Kind0Row899,n41SharedConditionalS10A5L7R1013J405T2Kind0Row902,n41SharedConditionalS10A5L7R1013J405T2Kind0Row904,n41SharedConditionalS10A5L7R1013J405T2Kind0Row905,n41SharedConditionalS10A5L7R1013J405T2Kind0Row906,n41SharedConditionalS10A5L7R1013J405T2Kind0Row908]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [891, 893, 895, 896, 897, 898, 899, 902, 904, 905, 906, 908] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row891_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row891 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row891_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row893_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row893 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row893_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row895_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row895 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row895_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row896_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row896 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row896_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row897_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row897 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row897_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row898_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row898 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row898_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row899_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row899 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row899_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row902_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row902 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row902_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row904_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row904 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row904_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row905_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row905 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row905_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row906_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row906 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row906_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row908_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row908 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row908_sub
end ProofLab.Erdos1011N41
