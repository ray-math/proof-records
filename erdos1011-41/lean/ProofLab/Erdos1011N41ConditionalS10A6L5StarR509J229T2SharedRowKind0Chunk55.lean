import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1788 : Erdos1011Row := ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1789 : Erdos1011Row := ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1790 : Erdos1011Row := ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1792 : Erdos1011Row := ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1793 : Erdos1011Row := ⟨[(8, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1795 : Erdos1011Row := ⟨[(38, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1796 : Erdos1011Row := ⟨[(39, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1798 : Erdos1011Row := ⟨[(878, (1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1799 : Erdos1011Row := ⟨[(13, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1800 : Erdos1011Row := ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1801 : Erdos1011Row := ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1802 : Erdos1011Row := ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1788,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1789,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1790,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1792,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1793,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1795,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1796,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1798,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1799,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1800,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1801,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1802]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [1788, 1789, 1790, 1792, 1793, 1795, 1796, 1798, 1799, 1800, 1801, 1802] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1788_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1788 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1788_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1789_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1789 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1789_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1790_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1790 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1790_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1792_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1792 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1792_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1793_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1793 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1793_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1795_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1795 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1795_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1796_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1796 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1796_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1798_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1798 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1798_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1799_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1799 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1799_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1800_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1800 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1800_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1801_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1801 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1801_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1802_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1802 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1802_sub
end ProofLab.Erdos1011N41
