import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1819 : Erdos1011Row := ⟨[(29, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1823 : Erdos1011Row := ⟨[(900, (1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1824 : Erdos1011Row := ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1825 : Erdos1011Row := ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1826 : Erdos1011Row := ⟨[(89, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1829 : Erdos1011Row := ⟨[(8, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1830 : Erdos1011Row := ⟨[(9, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1831 : Erdos1011Row := ⟨[(58, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1832 : Erdos1011Row := ⟨[(59, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1835 : Erdos1011Row := ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1838 : Erdos1011Row := ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1839 : Erdos1011Row := ⟨[(59, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk66 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1819,n41SharedS10A6L5StarR255J229T3Kind0Row1823,n41SharedS10A6L5StarR255J229T3Kind0Row1824,n41SharedS10A6L5StarR255J229T3Kind0Row1825,n41SharedS10A6L5StarR255J229T3Kind0Row1826,n41SharedS10A6L5StarR255J229T3Kind0Row1829,n41SharedS10A6L5StarR255J229T3Kind0Row1830,n41SharedS10A6L5StarR255J229T3Kind0Row1831,n41SharedS10A6L5StarR255J229T3Kind0Row1832,n41SharedS10A6L5StarR255J229T3Kind0Row1835,n41SharedS10A6L5StarR255J229T3Kind0Row1838,n41SharedS10A6L5StarR255J229T3Kind0Row1839]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk66_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk66 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1819, 1823, 1824, 1825, 1826, 1829, 1830, 1831, 1832, 1835, 1838, 1839] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk66_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk66, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk66_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1819_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1819 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk66_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1819_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1823_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1823 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1823_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1824_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1824 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1824_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1825_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1825 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1825_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1826_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1826 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1826_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1829_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1829 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1829_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1830_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1830 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1830_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1831_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1831 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1831_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1832_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1832 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1832_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1835_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1835 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1835_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1838_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1838 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1838_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1839_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1839 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1839_sub
end ProofLab.Erdos1011N41
