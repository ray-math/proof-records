import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row2148 : Erdos1011Row := ⟨[(58, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2150 : Erdos1011Row := ⟨[(68, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2159 : Erdos1011Row := ⟨[(8, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2161 : Erdos1011Row := ⟨[(78, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2165 : Erdos1011Row := ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2173 : Erdos1011Row := ⟨[(28, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2181 : Erdos1011Row := ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2184 : Erdos1011Row := ⟨[(28, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2190 : Erdos1011Row := ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2193 : Erdos1011Row := ⟨[(78, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2197 : Erdos1011Row := ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2199 : Erdos1011Row := ⟨[(8, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk52 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row2148,n41SharedS10A6L5StarR511J229T2Kind0Row2150,n41SharedS10A6L5StarR511J229T2Kind0Row2159,n41SharedS10A6L5StarR511J229T2Kind0Row2161,n41SharedS10A6L5StarR511J229T2Kind0Row2165,n41SharedS10A6L5StarR511J229T2Kind0Row2173,n41SharedS10A6L5StarR511J229T2Kind0Row2181,n41SharedS10A6L5StarR511J229T2Kind0Row2184,n41SharedS10A6L5StarR511J229T2Kind0Row2190,n41SharedS10A6L5StarR511J229T2Kind0Row2193,n41SharedS10A6L5StarR511J229T2Kind0Row2197,n41SharedS10A6L5StarR511J229T2Kind0Row2199]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk52_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk52 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [2148, 2150, 2159, 2161, 2165, 2173, 2181, 2184, 2190, 2193, 2197, 2199] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk52_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk52, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk52_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2148_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2148 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk52_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2148_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2150_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2150 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2150_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2159_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2159 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2159_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2161_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2161 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2161_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2165_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2165 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2165_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2173_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2173 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2173_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2181_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2181 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2181_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2184_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2184 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2184_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2190_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2190 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2190_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2193_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2193 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2193_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2197_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2197 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2197_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2199_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2199 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2199_sub
end ProofLab.Erdos1011N41
