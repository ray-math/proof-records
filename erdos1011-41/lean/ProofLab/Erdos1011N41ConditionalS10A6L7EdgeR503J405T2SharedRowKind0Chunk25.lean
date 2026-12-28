import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row721 : Erdos1011Row := ⟨[(29, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row722 : Erdos1011Row := ⟨[(69, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row723 : Erdos1011Row := ⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row724 : Erdos1011Row := ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row725 : Erdos1011Row := ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row726 : Erdos1011Row := ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row727 : Erdos1011Row := ⟨[(686, (1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row729 : Erdos1011Row := ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row730 : Erdos1011Row := ⟨[(19, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row731 : Erdos1011Row := ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row732 : Erdos1011Row := ⟨[(39, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row733 : Erdos1011Row := ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row721,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row722,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row723,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row724,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row725,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row726,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row727,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row729,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row730,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row731,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row732,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row733]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [721, 722, 723, 724, 725, 726, 727, 729, 730, 731, 732, 733] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row721_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row721 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row721_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row722_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row722 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row722_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row723_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row723 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row723_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row724_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row724 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row724_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row725_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row725 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row725_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row726_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row726 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row726_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row727_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row727 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row727_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row729_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row729 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row729_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row730_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row730 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row730_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row731_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row731 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row731_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row732_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row732 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row732_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row733_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row733 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row733_sub
end ProofLab.Erdos1011N41
