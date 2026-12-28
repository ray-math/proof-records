import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind1Row186 : Erdos1011Row := ⟨[(2028, (1 : Int)), (1004, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row187 : Erdos1011Row := ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row188 : Erdos1011Row := ⟨[(2030, (1 : Int)), (1006, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row189 : Erdos1011Row := ⟨[(2036, (1 : Int)), (1012, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row190 : Erdos1011Row := ⟨[(2038, (1 : Int)), (1014, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row191 : Erdos1011Row := ⟨[(2040, (1 : Int)), (1016, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row192 : Erdos1011Row := ⟨[(2052, (1 : Int)), (1028, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row193 : Erdos1011Row := ⟨[(2053, (1 : Int)), (1029, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row194 : Erdos1011Row := ⟨[(2054, (1 : Int)), (1030, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row195 : Erdos1011Row := ⟨[(2056, (1 : Int)), (1032, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row196 : Erdos1011Row := ⟨[(2057, (1 : Int)), (1033, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row197 : Erdos1011Row := ⟨[(2060, (1 : Int)), (1036, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind1Chunk11 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind1Row186,n41SharedS10A6L5StarR509J229T3Kind1Row187,n41SharedS10A6L5StarR509J229T3Kind1Row188,n41SharedS10A6L5StarR509J229T3Kind1Row189,n41SharedS10A6L5StarR509J229T3Kind1Row190,n41SharedS10A6L5StarR509J229T3Kind1Row191,n41SharedS10A6L5StarR509J229T3Kind1Row192,n41SharedS10A6L5StarR509J229T3Kind1Row193,n41SharedS10A6L5StarR509J229T3Kind1Row194,n41SharedS10A6L5StarR509J229T3Kind1Row195,n41SharedS10A6L5StarR509J229T3Kind1Row196,n41SharedS10A6L5StarR509J229T3Kind1Row197]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind1Chunk11_eq : n41SharedS10A6L5StarR509J229T3Kind1Chunk11 = erdos1011LPSelectRows (coverPreRows 10 5 509 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 509)) [186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind1Chunk11_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind1Chunk11, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind1Chunk11_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind1Row186_sub : n41SharedS10A6L5StarR509J229T3Kind1Row186 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk11_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row186_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row187_sub : n41SharedS10A6L5StarR509J229T3Kind1Row187 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row187_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row188_sub : n41SharedS10A6L5StarR509J229T3Kind1Row188 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row188_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row189_sub : n41SharedS10A6L5StarR509J229T3Kind1Row189 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row189_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row190_sub : n41SharedS10A6L5StarR509J229T3Kind1Row190 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row190_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row191_sub : n41SharedS10A6L5StarR509J229T3Kind1Row191 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row191_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row192_sub : n41SharedS10A6L5StarR509J229T3Kind1Row192 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row192_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row193_sub : n41SharedS10A6L5StarR509J229T3Kind1Row193 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row193_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row194_sub : n41SharedS10A6L5StarR509J229T3Kind1Row194 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row194_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row195_sub : n41SharedS10A6L5StarR509J229T3Kind1Row195 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row195_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row196_sub : n41SharedS10A6L5StarR509J229T3Kind1Row196 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row196_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row197_sub : n41SharedS10A6L5StarR509J229T3Kind1Row197 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row197_sub
end ProofLab.Erdos1011N41
