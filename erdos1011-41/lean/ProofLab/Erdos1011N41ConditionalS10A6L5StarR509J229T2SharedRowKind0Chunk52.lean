import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1714 : Erdos1011Row := ⟨[(36, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1716 : Erdos1011Row := ⟨[(39, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1724 : Erdos1011Row := ⟨[(45, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1725 : Erdos1011Row := ⟨[(46, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1727 : Erdos1011Row := ⟨[(49, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1736 : Erdos1011Row := ⟨[(15, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1737 : Erdos1011Row := ⟨[(16, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1738 : Erdos1011Row := ⟨[(17, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1740 : Erdos1011Row := ⟨[(45, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1741 : Erdos1011Row := ⟨[(46, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1742 : Erdos1011Row := ⟨[(47, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1743 : Erdos1011Row := ⟨[(49, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1714,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1716,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1724,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1725,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1727,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1736,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1737,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1738,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1740,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1741,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1742,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1743]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [1714, 1716, 1724, 1725, 1727, 1736, 1737, 1738, 1740, 1741, 1742, 1743] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1714_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1714 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1714_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1716_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1716 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1716_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1724_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1724 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1724_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1725_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1725 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1725_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1727_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1727 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1727_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1736_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1736 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1736_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1737_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1737 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1737_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1738_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1738 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1738_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1740_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1740 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1740_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1741_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1741 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1741_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1742_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1742 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1742_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1743_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1743 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1743_sub
end ProofLab.Erdos1011N41
