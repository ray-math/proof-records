import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row2204 : Erdos1011Row := ⟨[(78, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2209 : Erdos1011Row := ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2212 : Erdos1011Row := ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2215 : Erdos1011Row := ⟨[(78, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2219 : Erdos1011Row := ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2222 : Erdos1011Row := ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2227 : Erdos1011Row := ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2230 : Erdos1011Row := ⟨[(47, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2233 : Erdos1011Row := ⟨[(78, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2239 : Erdos1011Row := ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2241 : Erdos1011Row := ⟨[(47, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2244 : Erdos1011Row := ⟨[(78, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk53 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row2204,n41SharedS10A6L5StarR511J229T2Kind0Row2209,n41SharedS10A6L5StarR511J229T2Kind0Row2212,n41SharedS10A6L5StarR511J229T2Kind0Row2215,n41SharedS10A6L5StarR511J229T2Kind0Row2219,n41SharedS10A6L5StarR511J229T2Kind0Row2222,n41SharedS10A6L5StarR511J229T2Kind0Row2227,n41SharedS10A6L5StarR511J229T2Kind0Row2230,n41SharedS10A6L5StarR511J229T2Kind0Row2233,n41SharedS10A6L5StarR511J229T2Kind0Row2239,n41SharedS10A6L5StarR511J229T2Kind0Row2241,n41SharedS10A6L5StarR511J229T2Kind0Row2244]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk53_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk53 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [2204, 2209, 2212, 2215, 2219, 2222, 2227, 2230, 2233, 2239, 2241, 2244] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk53_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk53, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk53_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2204_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2204 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk53_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2204_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2209_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2209 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2209_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2212_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2212 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2212_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2215_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2215 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2215_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2219_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2219 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2219_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2222_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2222 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2222_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2227_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2227 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2227_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2230_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2230 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2230_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2233_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2233 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2233_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2239_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2239 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2239_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2241_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2241 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2241_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2244_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2244 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2244_sub
end ProofLab.Erdos1011N41
