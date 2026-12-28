import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1882 : Erdos1011Row := ⟨[(35, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1884 : Erdos1011Row := ⟨[(39, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1885 : Erdos1011Row := ⟨[(58, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1889 : Erdos1011Row := ⟨[(45, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1890 : Erdos1011Row := ⟨[(48, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1891 : Erdos1011Row := ⟨[(49, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1892 : Erdos1011Row := ⟨[(58, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1897 : Erdos1011Row := ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1900 : Erdos1011Row := ⟨[(45, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1901 : Erdos1011Row := ⟨[(48, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1902 : Erdos1011Row := ⟨[(49, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1903 : Erdos1011Row := ⟨[(58, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1882,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1884,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1885,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1889,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1890,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1891,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1892,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1897,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1900,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1901,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1902,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1903]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [1882, 1884, 1885, 1889, 1890, 1891, 1892, 1897, 1900, 1901, 1902, 1903] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1882_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1882 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1882_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1884_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1884 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1884_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1885_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1885 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1885_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1889_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1889 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1889_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1890_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1890 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1890_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1891_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1891 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1891_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1892_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1892 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1892_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1897_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1897 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1897_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1900_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1900 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1900_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1901_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1901 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1901_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1902_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1902 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1902_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1903_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1903 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1903_sub
end ProofLab.Erdos1011N41
