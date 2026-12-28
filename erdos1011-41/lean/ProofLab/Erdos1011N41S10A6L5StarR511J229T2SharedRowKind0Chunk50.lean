import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row2068 : Erdos1011Row := ⟨[(35, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2069 : Erdos1011Row := ⟨[(36, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2073 : Erdos1011Row := ⟨[(58, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2079 : Erdos1011Row := ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2082 : Erdos1011Row := ⟨[(8, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2084 : Erdos1011Row := ⟨[(35, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2085 : Erdos1011Row := ⟨[(36, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2089 : Erdos1011Row := ⟨[(58, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2096 : Erdos1011Row := ⟨[(15, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2097 : Erdos1011Row := ⟨[(16, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2100 : Erdos1011Row := ⟨[(35, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2101 : Erdos1011Row := ⟨[(36, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk50 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row2068,n41SharedS10A6L5StarR511J229T2Kind0Row2069,n41SharedS10A6L5StarR511J229T2Kind0Row2073,n41SharedS10A6L5StarR511J229T2Kind0Row2079,n41SharedS10A6L5StarR511J229T2Kind0Row2082,n41SharedS10A6L5StarR511J229T2Kind0Row2084,n41SharedS10A6L5StarR511J229T2Kind0Row2085,n41SharedS10A6L5StarR511J229T2Kind0Row2089,n41SharedS10A6L5StarR511J229T2Kind0Row2096,n41SharedS10A6L5StarR511J229T2Kind0Row2097,n41SharedS10A6L5StarR511J229T2Kind0Row2100,n41SharedS10A6L5StarR511J229T2Kind0Row2101]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk50_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk50 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [2068, 2069, 2073, 2079, 2082, 2084, 2085, 2089, 2096, 2097, 2100, 2101] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk50_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk50, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk50_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2068_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2068 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk50_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2068_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2069_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2069 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2069_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2073_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2073 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2073_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2079_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2079 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2079_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2082_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2082 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2082_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2084_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2084 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2084_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2085_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2085 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2085_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2089_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2089 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2089_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2096_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2096 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2096_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2097_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2097 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2097_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2100_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2100 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2100_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2101_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2101 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2101_sub
end ProofLab.Erdos1011N41
