import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1572 : Erdos1011Row := ⟨[(79, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1574 : Erdos1011Row := ⟨[(3, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1577 : Erdos1011Row := ⟨[(9, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1578 : Erdos1011Row := ⟨[(36, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1579 : Erdos1011Row := ⟨[(37, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1580 : Erdos1011Row := ⟨[(39, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1582 : Erdos1011Row := ⟨[(69, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1583 : Erdos1011Row := ⟨[(79, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1586 : Erdos1011Row := ⟨[(16, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1587 : Erdos1011Row := ⟨[(17, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1589 : Erdos1011Row := ⟨[(36, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1590 : Erdos1011Row := ⟨[(37, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1572,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1574,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1577,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1578,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1579,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1580,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1582,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1583,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1586,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1587,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1589,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1590]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1572, 1574, 1577, 1578, 1579, 1580, 1582, 1583, 1586, 1587, 1589, 1590] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1572_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1572 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1572_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1574_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1574 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1574_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1577_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1577 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1577_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1578_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1578 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1578_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1579_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1579 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1579_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1580_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1580 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1580_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1582_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1582 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1582_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1583_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1583 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1583_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1586_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1586 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1586_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1587_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1587 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1587_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1589_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1589 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1589_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1590_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1590 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1590_sub
end ProofLab.Erdos1011N41
