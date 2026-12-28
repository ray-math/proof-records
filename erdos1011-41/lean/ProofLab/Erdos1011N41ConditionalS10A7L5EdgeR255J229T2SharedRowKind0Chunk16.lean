import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row726 : Erdos1011Row := ⟨[(45, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row727 : Erdos1011Row := ⟨[(46, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row728 : Erdos1011Row := ⟨[(48, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row737 : Erdos1011Row := ⟨[(45, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row738 : Erdos1011Row := ⟨[(46, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row769 : Erdos1011Row := ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row772 : Erdos1011Row := ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row777 : Erdos1011Row := ⟨[(17, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row779 : Erdos1011Row := ⟨[(37, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row780 : Erdos1011Row := ⟨[(38, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row787 : Erdos1011Row := ⟨[(14, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row788 : Erdos1011Row := ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row726,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row727,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row728,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row737,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row738,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row769,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row772,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row777,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row779,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row780,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row787,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row788]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [726, 727, 728, 737, 738, 769, 772, 777, 779, 780, 787, 788] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row726_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row726 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row726_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row727_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row727 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row727_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row728_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row728 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row728_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row737_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row737 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row737_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row738_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row738 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row738_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row769_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row769 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row769_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row772_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row772 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row772_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row777_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row777 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row777_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row779_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row779 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row779_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row780_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row780 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row780_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row787_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row787 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row787_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row788_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row788 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row788_sub
end ProofLab.Erdos1011N41
