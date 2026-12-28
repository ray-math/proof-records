import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind1Row160 : Erdos1011Row := ⟨[(2092, (1 : Int)), (1068, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row161 : Erdos1011Row := ⟨[(2093, (1 : Int)), (1069, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row162 : Erdos1011Row := ⟨[(2094, (1 : Int)), (1070, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row163 : Erdos1011Row := ⟨[(2100, (1 : Int)), (1076, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row164 : Erdos1011Row := ⟨[(2102, (1 : Int)), (1078, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row165 : Erdos1011Row := ⟨[(2104, (1 : Int)), (1080, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row166 : Erdos1011Row := ⟨[(2116, (1 : Int)), (1092, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row167 : Erdos1011Row := ⟨[(2117, (1 : Int)), (1093, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row168 : Erdos1011Row := ⟨[(2118, (1 : Int)), (1094, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row169 : Erdos1011Row := ⟨[(2120, (1 : Int)), (1096, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row170 : Erdos1011Row := ⟨[(2124, (1 : Int)), (1100, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row171 : Erdos1011Row := ⟨[(2132, (1 : Int)), (1108, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind1Chunk9 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind1Row160,n41SharedS10A6L5StarR511J229T2Kind1Row161,n41SharedS10A6L5StarR511J229T2Kind1Row162,n41SharedS10A6L5StarR511J229T2Kind1Row163,n41SharedS10A6L5StarR511J229T2Kind1Row164,n41SharedS10A6L5StarR511J229T2Kind1Row165,n41SharedS10A6L5StarR511J229T2Kind1Row166,n41SharedS10A6L5StarR511J229T2Kind1Row167,n41SharedS10A6L5StarR511J229T2Kind1Row168,n41SharedS10A6L5StarR511J229T2Kind1Row169,n41SharedS10A6L5StarR511J229T2Kind1Row170,n41SharedS10A6L5StarR511J229T2Kind1Row171]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind1Chunk9_eq : n41SharedS10A6L5StarR511J229T2Kind1Chunk9 = erdos1011LPSelectRows (coverPreRows 10 5 511 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 511)) [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind1Chunk9_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind1Chunk9, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind1Chunk9_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind1Row160_sub : n41SharedS10A6L5StarR511J229T2Kind1Row160 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk9_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row160_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row161_sub : n41SharedS10A6L5StarR511J229T2Kind1Row161 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row161_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row162_sub : n41SharedS10A6L5StarR511J229T2Kind1Row162 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row162_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row163_sub : n41SharedS10A6L5StarR511J229T2Kind1Row163 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row163_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row164_sub : n41SharedS10A6L5StarR511J229T2Kind1Row164 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row164_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row165_sub : n41SharedS10A6L5StarR511J229T2Kind1Row165 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row165_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row166_sub : n41SharedS10A6L5StarR511J229T2Kind1Row166 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row166_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row167_sub : n41SharedS10A6L5StarR511J229T2Kind1Row167 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row167_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row168_sub : n41SharedS10A6L5StarR511J229T2Kind1Row168 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row168_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row169_sub : n41SharedS10A6L5StarR511J229T2Kind1Row169 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row169_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row170_sub : n41SharedS10A6L5StarR511J229T2Kind1Row170 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row170_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row171_sub : n41SharedS10A6L5StarR511J229T2Kind1Row171 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row171_sub
end ProofLab.Erdos1011N41
