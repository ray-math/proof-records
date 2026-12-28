import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1717 : Erdos1011Row := ⟨[(49, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1725 : Erdos1011Row := ⟨[(14, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1726 : Erdos1011Row := ⟨[(15, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1727 : Erdos1011Row := ⟨[(16, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1728 : Erdos1011Row := ⟨[(17, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1730 : Erdos1011Row := ⟨[(45, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1731 : Erdos1011Row := ⟨[(46, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1732 : Erdos1011Row := ⟨[(47, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1733 : Erdos1011Row := ⟨[(49, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1746 : Erdos1011Row := ⟨[(45, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1747 : Erdos1011Row := ⟨[(46, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1749 : Erdos1011Row := ⟨[(49, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1717,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1725,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1726,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1727,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1728,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1730,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1731,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1732,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1733,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1746,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1747,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1749]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [1717, 1725, 1726, 1727, 1728, 1730, 1731, 1732, 1733, 1746, 1747, 1749] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1717_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1717 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1717_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1725_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1725 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1725_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1726_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1726 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1726_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1727_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1727 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1727_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1728_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1728 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1728_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1730_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1730 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1730_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1731_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1731 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1731_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1732_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1732 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1732_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1733_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1733 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1733_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1746_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1746 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1746_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1747_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1747 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1747_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1749_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1749 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1749_sub
end ProofLab.Erdos1011N41
