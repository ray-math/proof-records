import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row283 : Erdos1011Row := ⟨[(46, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row299 : Erdos1011Row := ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row301 : Erdos1011Row := ⟨[(37, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row304 : Erdos1011Row := ⟨[(17, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row305 : Erdos1011Row := ⟨[(37, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row309 : Erdos1011Row := ⟨[(14, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row310 : Erdos1011Row := ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row311 : Erdos1011Row := ⟨[(47, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row315 : Erdos1011Row := ⟨[(47, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row323 : Erdos1011Row := ⟨[(15, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row324 : Erdos1011Row := ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row338 : Erdos1011Row := ⟨[(35, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row283,n41SharedConditionalS10A5L5R255J229T2Kind0Row299,n41SharedConditionalS10A5L5R255J229T2Kind0Row301,n41SharedConditionalS10A5L5R255J229T2Kind0Row304,n41SharedConditionalS10A5L5R255J229T2Kind0Row305,n41SharedConditionalS10A5L5R255J229T2Kind0Row309,n41SharedConditionalS10A5L5R255J229T2Kind0Row310,n41SharedConditionalS10A5L5R255J229T2Kind0Row311,n41SharedConditionalS10A5L5R255J229T2Kind0Row315,n41SharedConditionalS10A5L5R255J229T2Kind0Row323,n41SharedConditionalS10A5L5R255J229T2Kind0Row324,n41SharedConditionalS10A5L5R255J229T2Kind0Row338]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [283, 299, 301, 304, 305, 309, 310, 311, 315, 323, 324, 338] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row283_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row283 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row283_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row299_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row299 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row299_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row301_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row301 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row301_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row304_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row304 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row304_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row305_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row305 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row305_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row309_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row309 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row309_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row310_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row310 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row310_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row311_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row311 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row311_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row315_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row315 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row315_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row323_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row323 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row323_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row324_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row324 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row324_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row338_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row338 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row338_sub
end ProofLab.Erdos1011N41
