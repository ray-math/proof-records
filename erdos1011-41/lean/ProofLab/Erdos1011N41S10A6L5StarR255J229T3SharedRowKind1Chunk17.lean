import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind1Row245 : Erdos1011Row := ⟨[(2086, (1 : Int)), (1062, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row246 : Erdos1011Row := ⟨[(2088, (1 : Int)), (1064, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row247 : Erdos1011Row := ⟨[(2089, (1 : Int)), (1065, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row248 : Erdos1011Row := ⟨[(2092, (1 : Int)), (1068, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row249 : Erdos1011Row := ⟨[(2093, (1 : Int)), (1069, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row250 : Erdos1011Row := ⟨[(2094, (1 : Int)), (1070, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row251 : Erdos1011Row := ⟨[(2100, (1 : Int)), (1076, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row252 : Erdos1011Row := ⟨[(2102, (1 : Int)), (1078, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row253 : Erdos1011Row := ⟨[(2104, (1 : Int)), (1080, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row254 : Erdos1011Row := ⟨[(2116, (1 : Int)), (1092, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row255 : Erdos1011Row := ⟨[(2117, (1 : Int)), (1093, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row256 : Erdos1011Row := ⟨[(2118, (1 : Int)), (1094, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind1Chunk17 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind1Row245,n41SharedS10A6L5StarR255J229T3Kind1Row246,n41SharedS10A6L5StarR255J229T3Kind1Row247,n41SharedS10A6L5StarR255J229T3Kind1Row248,n41SharedS10A6L5StarR255J229T3Kind1Row249,n41SharedS10A6L5StarR255J229T3Kind1Row250,n41SharedS10A6L5StarR255J229T3Kind1Row251,n41SharedS10A6L5StarR255J229T3Kind1Row252,n41SharedS10A6L5StarR255J229T3Kind1Row253,n41SharedS10A6L5StarR255J229T3Kind1Row254,n41SharedS10A6L5StarR255J229T3Kind1Row255,n41SharedS10A6L5StarR255J229T3Kind1Row256]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind1Chunk17_eq : n41SharedS10A6L5StarR255J229T3Kind1Chunk17 = erdos1011LPSelectRows (coverPreRows 10 5 255 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind1Chunk17_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind1Chunk17, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind1Chunk17_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind1Row245_sub : n41SharedS10A6L5StarR255J229T3Kind1Row245 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk17_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row245_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row246_sub : n41SharedS10A6L5StarR255J229T3Kind1Row246 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row246_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row247_sub : n41SharedS10A6L5StarR255J229T3Kind1Row247 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row247_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row248_sub : n41SharedS10A6L5StarR255J229T3Kind1Row248 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row248_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row249_sub : n41SharedS10A6L5StarR255J229T3Kind1Row249 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row249_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row250_sub : n41SharedS10A6L5StarR255J229T3Kind1Row250 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row250_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row251_sub : n41SharedS10A6L5StarR255J229T3Kind1Row251 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row251_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row252_sub : n41SharedS10A6L5StarR255J229T3Kind1Row252 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row252_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row253_sub : n41SharedS10A6L5StarR255J229T3Kind1Row253 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row253_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row254_sub : n41SharedS10A6L5StarR255J229T3Kind1Row254 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row254_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row255_sub : n41SharedS10A6L5StarR255J229T3Kind1Row255 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row255_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row256_sub : n41SharedS10A6L5StarR255J229T3Kind1Row256 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row256_sub
end ProofLab.Erdos1011N41
