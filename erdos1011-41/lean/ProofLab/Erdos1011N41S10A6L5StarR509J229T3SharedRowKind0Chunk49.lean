import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind0Row1804 : Erdos1011Row := ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1806 : Erdos1011Row := ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1809 : Erdos1011Row := ⟨[(886, (1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1810 : Erdos1011Row := ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1812 : Erdos1011Row := ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1813 : Erdos1011Row := ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1818 : Erdos1011Row := ⟨[(28, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1820 : Erdos1011Row := ⟨[(48, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1824 : Erdos1011Row := ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1829 : Erdos1011Row := ⟨[(8, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1831 : Erdos1011Row := ⟨[(58, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1835 : Erdos1011Row := ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind0Chunk49 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind0Row1804,n41SharedS10A6L5StarR509J229T3Kind0Row1806,n41SharedS10A6L5StarR509J229T3Kind0Row1809,n41SharedS10A6L5StarR509J229T3Kind0Row1810,n41SharedS10A6L5StarR509J229T3Kind0Row1812,n41SharedS10A6L5StarR509J229T3Kind0Row1813,n41SharedS10A6L5StarR509J229T3Kind0Row1818,n41SharedS10A6L5StarR509J229T3Kind0Row1820,n41SharedS10A6L5StarR509J229T3Kind0Row1824,n41SharedS10A6L5StarR509J229T3Kind0Row1829,n41SharedS10A6L5StarR509J229T3Kind0Row1831,n41SharedS10A6L5StarR509J229T3Kind0Row1835]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk49_eq : n41SharedS10A6L5StarR509J229T3Kind0Chunk49 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 3) [1804, 1806, 1809, 1810, 1812, 1813, 1818, 1820, 1824, 1829, 1831, 1835] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk49_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind0Chunk49, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind0Chunk49_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1804_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1804 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk49_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1804_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1806_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1806 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1806_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1809_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1809 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1809_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1810_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1810 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1810_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1812_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1812 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1812_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1813_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1813 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1813_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1818_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1818 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1818_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1820_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1820 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1820_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1824_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1824 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1824_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1829_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1829 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1829_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1831_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1831 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1831_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1835_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1835 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1835_sub
end ProofLab.Erdos1011N41
