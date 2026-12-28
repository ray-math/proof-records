import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind1Row198 : Erdos1011Row := ⟨[(2061, (1 : Int)), (1037, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row199 : Erdos1011Row := ⟨[(2062, (1 : Int)), (1038, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row200 : Erdos1011Row := ⟨[(2068, (1 : Int)), (1044, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row201 : Erdos1011Row := ⟨[(2070, (1 : Int)), (1046, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row202 : Erdos1011Row := ⟨[(2072, (1 : Int)), (1048, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row203 : Erdos1011Row := ⟨[(2084, (1 : Int)), (1060, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row204 : Erdos1011Row := ⟨[(2085, (1 : Int)), (1061, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row205 : Erdos1011Row := ⟨[(2086, (1 : Int)), (1062, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row206 : Erdos1011Row := ⟨[(2088, (1 : Int)), (1064, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row207 : Erdos1011Row := ⟨[(2089, (1 : Int)), (1065, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row208 : Erdos1011Row := ⟨[(2092, (1 : Int)), (1068, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row209 : Erdos1011Row := ⟨[(2093, (1 : Int)), (1069, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind1Chunk12 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind1Row198,n41SharedS10A6L5StarR509J229T3Kind1Row199,n41SharedS10A6L5StarR509J229T3Kind1Row200,n41SharedS10A6L5StarR509J229T3Kind1Row201,n41SharedS10A6L5StarR509J229T3Kind1Row202,n41SharedS10A6L5StarR509J229T3Kind1Row203,n41SharedS10A6L5StarR509J229T3Kind1Row204,n41SharedS10A6L5StarR509J229T3Kind1Row205,n41SharedS10A6L5StarR509J229T3Kind1Row206,n41SharedS10A6L5StarR509J229T3Kind1Row207,n41SharedS10A6L5StarR509J229T3Kind1Row208,n41SharedS10A6L5StarR509J229T3Kind1Row209]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind1Chunk12_eq : n41SharedS10A6L5StarR509J229T3Kind1Chunk12 = erdos1011LPSelectRows (coverPreRows 10 5 509 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 509)) [198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind1Chunk12_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind1Chunk12, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind1Chunk12_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind1Row198_sub : n41SharedS10A6L5StarR509J229T3Kind1Row198 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk12_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row198_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row199_sub : n41SharedS10A6L5StarR509J229T3Kind1Row199 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row199_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row200_sub : n41SharedS10A6L5StarR509J229T3Kind1Row200 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row200_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row201_sub : n41SharedS10A6L5StarR509J229T3Kind1Row201 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row201_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row202_sub : n41SharedS10A6L5StarR509J229T3Kind1Row202 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row202_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row203_sub : n41SharedS10A6L5StarR509J229T3Kind1Row203 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row203_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row204_sub : n41SharedS10A6L5StarR509J229T3Kind1Row204 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row204_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row205_sub : n41SharedS10A6L5StarR509J229T3Kind1Row205 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row205_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row206_sub : n41SharedS10A6L5StarR509J229T3Kind1Row206 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row206_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row207_sub : n41SharedS10A6L5StarR509J229T3Kind1Row207 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row207_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row208_sub : n41SharedS10A6L5StarR509J229T3Kind1Row208 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row208_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row209_sub : n41SharedS10A6L5StarR509J229T3Kind1Row209 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row209_sub
end ProofLab.Erdos1011N41
