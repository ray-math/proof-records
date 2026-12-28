import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1738 : Erdos1011Row := ⟨[(17, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1740 : Erdos1011Row := ⟨[(45, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1741 : Erdos1011Row := ⟨[(46, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1742 : Erdos1011Row := ⟨[(47, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1743 : Erdos1011Row := ⟨[(49, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1746 : Erdos1011Row := ⟨[(59, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1748 : Erdos1011Row := ⟨[(69, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1749 : Erdos1011Row := ⟨[(79, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1755 : Erdos1011Row := ⟨[(29, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1756 : Erdos1011Row := ⟨[(45, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1757 : Erdos1011Row := ⟨[(46, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1758 : Erdos1011Row := ⟨[(47, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1738,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1740,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1741,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1742,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1743,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1746,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1748,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1749,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1755,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1756,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1757,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1758]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1738, 1740, 1741, 1742, 1743, 1746, 1748, 1749, 1755, 1756, 1757, 1758] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1738_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1738 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1738_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1740_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1740 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1740_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1741_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1741 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1741_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1742_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1742 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1742_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1743_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1743 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1743_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1746_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1746 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1746_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1748_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1748 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1748_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1749_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1749 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1749_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1755_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1755 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1755_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1756_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1756 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1756_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1757_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1757 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1757_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1758_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1758 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1758_sub
end ProofLab.Erdos1011N41
