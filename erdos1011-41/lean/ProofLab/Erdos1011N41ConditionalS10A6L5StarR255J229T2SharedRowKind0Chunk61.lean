import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1638 : Erdos1011Row := ⟨[(59, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1640 : Erdos1011Row := ⟨[(69, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1641 : Erdos1011Row := ⟨[(79, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1645 : Erdos1011Row := ⟨[(17, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1657 : Erdos1011Row := ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1660 : Erdos1011Row := ⟨[(59, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1662 : Erdos1011Row := ⟨[(69, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1663 : Erdos1011Row := ⟨[(79, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1669 : Erdos1011Row := ⟨[(9, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1673 : Erdos1011Row := ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1676 : Erdos1011Row := ⟨[(59, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1678 : Erdos1011Row := ⟨[(69, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1638,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1640,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1641,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1645,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1657,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1660,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1662,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1663,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1669,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1673,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1676,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1678]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1638, 1640, 1641, 1645, 1657, 1660, 1662, 1663, 1669, 1673, 1676, 1678] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1638_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1638 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1638_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1640_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1640 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1640_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1641_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1641 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1641_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1645_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1645 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1645_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1657_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1657 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1657_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1660_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1660 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1660_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1662_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1662 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1662_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1663_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1663 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1663_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1669_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1669 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1669_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1673_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1673 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1673_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1676_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1676 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1676_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1678_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1678 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1678_sub
end ProofLab.Erdos1011N41
