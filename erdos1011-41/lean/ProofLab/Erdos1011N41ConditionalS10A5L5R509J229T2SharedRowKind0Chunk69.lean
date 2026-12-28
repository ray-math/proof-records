import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1896 : Erdos1011Row := ⟨[(58, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1897 : Erdos1011Row := ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1899 : Erdos1011Row := ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1902 : Erdos1011Row := ⟨[(35, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1903 : Erdos1011Row := ⟨[(36, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1907 : Erdos1011Row := ⟨[(58, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1908 : Erdos1011Row := ⟨[(59, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1909 : Erdos1011Row := ⟨[(68, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1910 : Erdos1011Row := ⟨[(69, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1913 : Erdos1011Row := ⟨[(45, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1914 : Erdos1011Row := ⟨[(46, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1918 : Erdos1011Row := ⟨[(58, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row1896,n41SharedConditionalS10A5L5R509J229T2Kind0Row1897,n41SharedConditionalS10A5L5R509J229T2Kind0Row1899,n41SharedConditionalS10A5L5R509J229T2Kind0Row1902,n41SharedConditionalS10A5L5R509J229T2Kind0Row1903,n41SharedConditionalS10A5L5R509J229T2Kind0Row1907,n41SharedConditionalS10A5L5R509J229T2Kind0Row1908,n41SharedConditionalS10A5L5R509J229T2Kind0Row1909,n41SharedConditionalS10A5L5R509J229T2Kind0Row1910,n41SharedConditionalS10A5L5R509J229T2Kind0Row1913,n41SharedConditionalS10A5L5R509J229T2Kind0Row1914,n41SharedConditionalS10A5L5R509J229T2Kind0Row1918]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [1896, 1897, 1899, 1902, 1903, 1907, 1908, 1909, 1910, 1913, 1914, 1918] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1896_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1896 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1896_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1897_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1897 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1897_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1899_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1899 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1899_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1902_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1902 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1902_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1903_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1903 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1903_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1907_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1907 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1907_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1908_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1908 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1908_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1909_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1909 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1909_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1910_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1910 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1910_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1913_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1913 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1913_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1914_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1914 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1914_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1918_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1918 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1918_sub
end ProofLab.Erdos1011N41
