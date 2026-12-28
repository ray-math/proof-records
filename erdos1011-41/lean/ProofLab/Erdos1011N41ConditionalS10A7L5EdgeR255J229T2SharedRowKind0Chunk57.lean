import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2685 : Erdos1011Row := ⟨[(45, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2686 : Erdos1011Row := ⟨[(46, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2687 : Erdos1011Row := ⟨[(47, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2688 : Erdos1011Row := ⟨[(48, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2689 : Erdos1011Row := ⟨[(49, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2705 : Erdos1011Row := ⟨[(28, (1 : Int)), (1112, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2706 : Erdos1011Row := ⟨[(29, (1 : Int)), (1112, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2707 : Erdos1011Row := ⟨[(45, (1 : Int)), (1112, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2708 : Erdos1011Row := ⟨[(46, (1 : Int)), (1112, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2709 : Erdos1011Row := ⟨[(47, (1 : Int)), (1112, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2710 : Erdos1011Row := ⟨[(48, (1 : Int)), (1112, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2711 : Erdos1011Row := ⟨[(49, (1 : Int)), (1112, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2685,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2686,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2687,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2688,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2689,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2705,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2706,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2707,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2708,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2709,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2710,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2711]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [2685, 2686, 2687, 2688, 2689, 2705, 2706, 2707, 2708, 2709, 2710, 2711] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2685_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2685 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2685_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2686_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2686 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2686_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2687_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2687 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2687_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2688_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2688 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2688_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2689_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2689 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2689_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2705_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2705 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2705_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2706_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2706 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2706_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2707_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2707 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2707_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2708_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2708 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2708_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2709_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2709 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2709_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2710_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2710 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2710_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2711_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2711 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2711_sub
end ProofLab.Erdos1011N41
