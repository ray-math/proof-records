import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row87 : Erdos1011Row := ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row102 : Erdos1011Row := ⟨[(45, (1 : Int)), (48, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row105 : Erdos1011Row := ⟨[(46, (1 : Int)), (48, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row107 : Erdos1011Row := ⟨[(47, (1 : Int)), (48, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row133 : Erdos1011Row := ⟨[(58, (1 : Int)), (69, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row134 : Erdos1011Row := ⟨[(58, (1 : Int)), (79, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row136 : Erdos1011Row := ⟨[(59, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row137 : Erdos1011Row := ⟨[(59, (1 : Int)), (78, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row139 : Erdos1011Row := ⟨[(68, (1 : Int)), (79, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row140 : Erdos1011Row := ⟨[(69, (1 : Int)), (78, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row170 : Erdos1011Row := ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row172 : Erdos1011Row := ⟨[(35, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk2 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row87,n41SharedS10A6L5StarR511J229T2Kind0Row102,n41SharedS10A6L5StarR511J229T2Kind0Row105,n41SharedS10A6L5StarR511J229T2Kind0Row107,n41SharedS10A6L5StarR511J229T2Kind0Row133,n41SharedS10A6L5StarR511J229T2Kind0Row134,n41SharedS10A6L5StarR511J229T2Kind0Row136,n41SharedS10A6L5StarR511J229T2Kind0Row137,n41SharedS10A6L5StarR511J229T2Kind0Row139,n41SharedS10A6L5StarR511J229T2Kind0Row140,n41SharedS10A6L5StarR511J229T2Kind0Row170,n41SharedS10A6L5StarR511J229T2Kind0Row172]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk2_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [87, 102, 105, 107, 133, 134, 136, 137, 139, 140, 170, 172] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk2_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk2, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row87_sub : n41SharedS10A6L5StarR511J229T2Kind0Row87 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row87_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row102_sub : n41SharedS10A6L5StarR511J229T2Kind0Row102 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row102_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row105_sub : n41SharedS10A6L5StarR511J229T2Kind0Row105 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row105_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row107_sub : n41SharedS10A6L5StarR511J229T2Kind0Row107 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row107_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row133_sub : n41SharedS10A6L5StarR511J229T2Kind0Row133 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row133_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row134_sub : n41SharedS10A6L5StarR511J229T2Kind0Row134 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row134_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row136_sub : n41SharedS10A6L5StarR511J229T2Kind0Row136 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row136_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row137_sub : n41SharedS10A6L5StarR511J229T2Kind0Row137 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row137_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row139_sub : n41SharedS10A6L5StarR511J229T2Kind0Row139 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row139_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row140_sub : n41SharedS10A6L5StarR511J229T2Kind0Row140 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row140_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row170_sub : n41SharedS10A6L5StarR511J229T2Kind0Row170 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row170_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row172_sub : n41SharedS10A6L5StarR511J229T2Kind0Row172 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row172_sub
end ProofLab.Erdos1011N41
