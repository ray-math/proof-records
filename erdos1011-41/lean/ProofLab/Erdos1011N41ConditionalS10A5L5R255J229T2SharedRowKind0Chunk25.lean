import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row887 : Erdos1011Row := ⟨[(47, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row890 : Erdos1011Row := ⟨[(58, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row891 : Erdos1011Row := ⟨[(78, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row894 : Erdos1011Row := ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row895 : Erdos1011Row := ⟨[(17, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row897 : Erdos1011Row := ⟨[(45, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row901 : Erdos1011Row := ⟨[(58, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row902 : Erdos1011Row := ⟨[(78, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row907 : Erdos1011Row := ⟨[(28, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row908 : Erdos1011Row := ⟨[(45, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row909 : Erdos1011Row := ⟨[(47, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row912 : Erdos1011Row := ⟨[(58, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row887,n41SharedConditionalS10A5L5R255J229T2Kind0Row890,n41SharedConditionalS10A5L5R255J229T2Kind0Row891,n41SharedConditionalS10A5L5R255J229T2Kind0Row894,n41SharedConditionalS10A5L5R255J229T2Kind0Row895,n41SharedConditionalS10A5L5R255J229T2Kind0Row897,n41SharedConditionalS10A5L5R255J229T2Kind0Row901,n41SharedConditionalS10A5L5R255J229T2Kind0Row902,n41SharedConditionalS10A5L5R255J229T2Kind0Row907,n41SharedConditionalS10A5L5R255J229T2Kind0Row908,n41SharedConditionalS10A5L5R255J229T2Kind0Row909,n41SharedConditionalS10A5L5R255J229T2Kind0Row912]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [887, 890, 891, 894, 895, 897, 901, 902, 907, 908, 909, 912] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row887_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row887 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row887_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row890_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row890 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row890_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row891_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row891 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row891_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row894_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row894 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row894_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row895_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row895 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row895_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row897_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row897 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row897_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row901_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row901 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row901_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row902_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row902 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row902_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row907_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row907 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row907_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row908_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row908 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row908_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row909_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row909 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row909_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row912_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row912 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row912_sub
end ProofLab.Erdos1011N41
