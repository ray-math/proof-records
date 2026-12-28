import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row737 : Erdos1011Row := ⟨[(69, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row739 : Erdos1011Row := ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row740 : Erdos1011Row := ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row744 : Erdos1011Row := ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row747 : Erdos1011Row := ⟨[(26, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row751 : Erdos1011Row := ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row758 : Erdos1011Row := ⟨[(742, (1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row759 : Erdos1011Row := ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row760 : Erdos1011Row := ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row773 : Erdos1011Row := ⟨[(748, (1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row774 : Erdos1011Row := ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row778 : Erdos1011Row := ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row737,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row739,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row740,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row744,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row747,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row751,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row758,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row759,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row760,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row773,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row774,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row778]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [737, 739, 740, 744, 747, 751, 758, 759, 760, 773, 774, 778] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row737_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row737 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row737_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row739_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row739 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row739_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row740_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row740 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row740_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row744_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row744 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row744_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row747_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row747 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row747_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row751_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row751 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row751_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row758_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row758 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row758_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row759_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row759 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row759_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row760_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row760 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row760_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row773_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row773 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row773_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row774_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row774 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row774_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row778_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row778 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row778_sub
end ProofLab.Erdos1011N41
