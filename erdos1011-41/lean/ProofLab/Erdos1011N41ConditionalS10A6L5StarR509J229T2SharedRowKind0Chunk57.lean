import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1815 : Erdos1011Row := ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1818 : Erdos1011Row := ⟨[(28, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1820 : Erdos1011Row := ⟨[(48, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1821 : Erdos1011Row := ⟨[(49, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1823 : Erdos1011Row := ⟨[(900, (1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1824 : Erdos1011Row := ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1825 : Erdos1011Row := ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1829 : Erdos1011Row := ⟨[(8, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1831 : Erdos1011Row := ⟨[(58, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1835 : Erdos1011Row := ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1838 : Erdos1011Row := ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1843 : Erdos1011Row := ⟨[(28, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1815,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1818,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1820,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1821,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1823,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1824,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1825,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1829,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1831,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1835,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1838,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1843]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [1815, 1818, 1820, 1821, 1823, 1824, 1825, 1829, 1831, 1835, 1838, 1843] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1815_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1815 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1815_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1818_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1818 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1818_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1820_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1820 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1820_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1821_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1821 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1821_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1823_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1823 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1823_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1824_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1824 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1824_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1825_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1825 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1825_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1829_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1829 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1829_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1831_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1831 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1831_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1835_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1835 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1835_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1838_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1838 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1838_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1843_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1843 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1843_sub
end ProofLab.Erdos1011N41
