import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2075 : Erdos1011Row := ⟨[(68, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2079 : Erdos1011Row := ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2084 : Erdos1011Row := ⟨[(35, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2085 : Erdos1011Row := ⟨[(36, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2087 : Erdos1011Row := ⟨[(39, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2089 : Erdos1011Row := ⟨[(58, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2091 : Erdos1011Row := ⟨[(68, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2096 : Erdos1011Row := ⟨[(15, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2097 : Erdos1011Row := ⟨[(16, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2100 : Erdos1011Row := ⟨[(35, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2101 : Erdos1011Row := ⟨[(36, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2103 : Erdos1011Row := ⟨[(39, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2075,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2079,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2084,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2085,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2087,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2089,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2091,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2096,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2097,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2100,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2101,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2103]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [2075, 2079, 2084, 2085, 2087, 2089, 2091, 2096, 2097, 2100, 2101, 2103] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2075_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2075 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2075_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2079_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2079 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2079_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2084_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2084 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2084_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2085_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2085 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2085_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2087_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2087 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2087_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2089_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2089 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2089_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2091_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2091 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2091_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2096_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2096 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2096_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2097_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2097 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2097_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2100_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2100 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2100_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2101_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2101 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2101_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2103_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2103 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2103_sub
end ProofLab.Erdos1011N41
