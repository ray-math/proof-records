import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row715 : Erdos1011Row := ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row716 : Erdos1011Row := ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row717 : Erdos1011Row := ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row718 : Erdos1011Row := ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row719 : Erdos1011Row := ⟨[(678, (1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row720 : Erdos1011Row := ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row721 : Erdos1011Row := ⟨[(19, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row722 : Erdos1011Row := ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row724 : Erdos1011Row := ⟨[(26, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row725 : Erdos1011Row := ⟨[(29, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row726 : Erdos1011Row := ⟨[(69, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row727 : Erdos1011Row := ⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row715,n41SharedConditionalS10A5L7R503J405T2Kind0Row716,n41SharedConditionalS10A5L7R503J405T2Kind0Row717,n41SharedConditionalS10A5L7R503J405T2Kind0Row718,n41SharedConditionalS10A5L7R503J405T2Kind0Row719,n41SharedConditionalS10A5L7R503J405T2Kind0Row720,n41SharedConditionalS10A5L7R503J405T2Kind0Row721,n41SharedConditionalS10A5L7R503J405T2Kind0Row722,n41SharedConditionalS10A5L7R503J405T2Kind0Row724,n41SharedConditionalS10A5L7R503J405T2Kind0Row725,n41SharedConditionalS10A5L7R503J405T2Kind0Row726,n41SharedConditionalS10A5L7R503J405T2Kind0Row727]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [715, 716, 717, 718, 719, 720, 721, 722, 724, 725, 726, 727] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row715_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row715 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row715_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row716_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row716 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row716_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row717_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row717 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row717_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row718_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row718 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row718_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row719_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row719 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row719_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row720_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row720 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row720_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row721_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row721 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row721_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row722_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row722 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row722_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row724_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row724 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row724_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row725_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row725 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row725_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row726_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row726 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row726_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row727_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row727 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row727_sub
end ProofLab.Erdos1011N41
