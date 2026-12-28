import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row564 : Erdos1011Row := ⟨[(35, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row569 : Erdos1011Row := ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row571 : Erdos1011Row := ⟨[(35, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row572 : Erdos1011Row := ⟨[(38, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row575 : Erdos1011Row := ⟨[(45, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row579 : Erdos1011Row := ⟨[(14, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row580 : Erdos1011Row := ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row582 : Erdos1011Row := ⟨[(45, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row583 : Erdos1011Row := ⟨[(48, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row589 : Erdos1011Row := ⟨[(45, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row618 : Erdos1011Row := ⟨[(3, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row621 : Erdos1011Row := ⟨[(36, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row564,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row569,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row571,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row572,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row575,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row579,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row580,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row582,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row583,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row589,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row618,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row621]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [564, 569, 571, 572, 575, 579, 580, 582, 583, 589, 618, 621] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row564_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row564 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row564_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row569_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row569 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row569_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row571_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row571 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row571_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row572_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row572 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row572_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row575_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row575 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row575_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row579_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row579 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row579_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row580_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row580 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row580_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row582_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row582 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row582_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row583_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row583 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row583_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row589_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row589 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row589_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row618_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row618 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row618_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row621_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row621 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row621_sub
end ProofLab.Erdos1011N41
