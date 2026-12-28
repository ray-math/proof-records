import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1883 : Erdos1011Row := ⟨[(38, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1884 : Erdos1011Row := ⟨[(39, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1886 : Erdos1011Row := ⟨[(59, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1889 : Erdos1011Row := ⟨[(45, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1890 : Erdos1011Row := ⟨[(48, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1891 : Erdos1011Row := ⟨[(49, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1892 : Erdos1011Row := ⟨[(58, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1893 : Erdos1011Row := ⟨[(59, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1896 : Erdos1011Row := ⟨[(14, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1897 : Erdos1011Row := ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1900 : Erdos1011Row := ⟨[(45, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1901 : Erdos1011Row := ⟨[(48, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1883,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1884,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1886,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1889,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1890,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1891,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1892,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1893,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1896,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1897,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1900,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1901]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1883, 1884, 1886, 1889, 1890, 1891, 1892, 1893, 1896, 1897, 1900, 1901] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1883_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1883 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1883_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1884_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1884 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1884_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1886_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1886 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1886_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1889_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1889 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1889_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1890_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1890 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1890_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1891_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1891 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1891_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1892_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1892 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1892_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1893_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1893 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1893_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1896_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1896 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1896_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1897_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1897 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1897_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1900_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1900 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1900_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1901_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1901 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1901_sub
end ProofLab.Erdos1011N41
