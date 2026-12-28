import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row501 : Erdos1011Row := ⟨[(27, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row502 : Erdos1011Row := ⟨[(28, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row503 : Erdos1011Row := ⟨[(47, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row504 : Erdos1011Row := ⟨[(48, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row505 : Erdos1011Row := ⟨[(78, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row506 : Erdos1011Row := ⟨[(516, (1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row507 : Erdos1011Row := ⟨[(57, (1 : Int)), (516, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row508 : Erdos1011Row := ⟨[(58, (1 : Int)), (516, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row510 : Erdos1011Row := ⟨[(517, (1 : Int)), (5, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row511 : Erdos1011Row := ⟨[(5, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row514 : Erdos1011Row := ⟨[(57, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row515 : Erdos1011Row := ⟨[(58, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row501,n41SharedConditionalS10A5L7R503J405T2Kind0Row502,n41SharedConditionalS10A5L7R503J405T2Kind0Row503,n41SharedConditionalS10A5L7R503J405T2Kind0Row504,n41SharedConditionalS10A5L7R503J405T2Kind0Row505,n41SharedConditionalS10A5L7R503J405T2Kind0Row506,n41SharedConditionalS10A5L7R503J405T2Kind0Row507,n41SharedConditionalS10A5L7R503J405T2Kind0Row508,n41SharedConditionalS10A5L7R503J405T2Kind0Row510,n41SharedConditionalS10A5L7R503J405T2Kind0Row511,n41SharedConditionalS10A5L7R503J405T2Kind0Row514,n41SharedConditionalS10A5L7R503J405T2Kind0Row515]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [501, 502, 503, 504, 505, 506, 507, 508, 510, 511, 514, 515] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row501_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row501 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row501_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row502_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row502 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row502_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row503_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row503 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row503_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row504_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row504 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row504_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row505_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row505 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row505_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row506_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row506 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row506_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row507_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row507 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row507_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row508_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row508 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row508_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row510_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row510 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row510_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row511_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row511 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row511_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row514_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row514 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row514_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row515_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row515 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row515_sub
end ProofLab.Erdos1011N41
