import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1523 : Erdos1011Row := ⟨[(69, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1524 : Erdos1011Row := ⟨[(79, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1530 : Erdos1011Row := ⟨[(69, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1531 : Erdos1011Row := ⟨[(79, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1534 : Erdos1011Row := ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1535 : Erdos1011Row := ⟨[(17, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1537 : Erdos1011Row := ⟨[(46, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1541 : Erdos1011Row := ⟨[(69, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1542 : Erdos1011Row := ⟨[(79, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1547 : Erdos1011Row := ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1552 : Erdos1011Row := ⟨[(69, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1553 : Erdos1011Row := ⟨[(79, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1523,n41SharedConditionalS10A5L5R255J229T2Kind0Row1524,n41SharedConditionalS10A5L5R255J229T2Kind0Row1530,n41SharedConditionalS10A5L5R255J229T2Kind0Row1531,n41SharedConditionalS10A5L5R255J229T2Kind0Row1534,n41SharedConditionalS10A5L5R255J229T2Kind0Row1535,n41SharedConditionalS10A5L5R255J229T2Kind0Row1537,n41SharedConditionalS10A5L5R255J229T2Kind0Row1541,n41SharedConditionalS10A5L5R255J229T2Kind0Row1542,n41SharedConditionalS10A5L5R255J229T2Kind0Row1547,n41SharedConditionalS10A5L5R255J229T2Kind0Row1552,n41SharedConditionalS10A5L5R255J229T2Kind0Row1553]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1523, 1524, 1530, 1531, 1534, 1535, 1537, 1541, 1542, 1547, 1552, 1553] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1523_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1523 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1523_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1524_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1524 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1524_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1530_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1530 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1530_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1531_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1531 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1531_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1534_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1534 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1534_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1535_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1535 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1535_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1537_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1537 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1537_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1541_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1541 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1541_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1542_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1542 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1542_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1547_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1547 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1547_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1552_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1552 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1552_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1553_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1553 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1553_sub
end ProofLab.Erdos1011N41
