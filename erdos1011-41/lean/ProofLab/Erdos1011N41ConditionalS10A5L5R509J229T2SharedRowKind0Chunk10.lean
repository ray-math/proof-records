import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row418 : Erdos1011Row := ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row419 : Erdos1011Row := ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row420 : Erdos1011Row := ⟨[(46, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row421 : Erdos1011Row := ⟨[(47, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row428 : Erdos1011Row := ⟨[(47, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row442 : Erdos1011Row := ⟨[(15, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row444 : Erdos1011Row := ⟨[(17, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row455 : Erdos1011Row := ⟨[(329, (1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row456 : Erdos1011Row := ⟨[(2, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row457 : Erdos1011Row := ⟨[(5, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row458 : Erdos1011Row := ⟨[(6, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row459 : Erdos1011Row := ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row418,n41SharedConditionalS10A5L5R509J229T2Kind0Row419,n41SharedConditionalS10A5L5R509J229T2Kind0Row420,n41SharedConditionalS10A5L5R509J229T2Kind0Row421,n41SharedConditionalS10A5L5R509J229T2Kind0Row428,n41SharedConditionalS10A5L5R509J229T2Kind0Row442,n41SharedConditionalS10A5L5R509J229T2Kind0Row444,n41SharedConditionalS10A5L5R509J229T2Kind0Row455,n41SharedConditionalS10A5L5R509J229T2Kind0Row456,n41SharedConditionalS10A5L5R509J229T2Kind0Row457,n41SharedConditionalS10A5L5R509J229T2Kind0Row458,n41SharedConditionalS10A5L5R509J229T2Kind0Row459]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [418, 419, 420, 421, 428, 442, 444, 455, 456, 457, 458, 459] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row418_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row418 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row418_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row419_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row419 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row419_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row420_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row420 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row420_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row421_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row421 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row421_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row428_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row428 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row428_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row442_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row442 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row442_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row444_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row444 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row444_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row455_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row455 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row455_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row456_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row456 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row456_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row457_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row457 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row457_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row458_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row458 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row458_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row459_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row459 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row459_sub
end ProofLab.Erdos1011N41
