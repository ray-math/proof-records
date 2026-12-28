import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind1Row258 : Erdos1011Row := ⟨[(2124, (1 : Int)), (1100, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row259 : Erdos1011Row := ⟨[(2132, (1 : Int)), (1108, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind1Chunk14 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind1Row258,n41SharedS10A6L5StarR255J229T4Kind1Row259]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind1Chunk14_eq : n41SharedS10A6L5StarR255J229T4Kind1Chunk14 = erdos1011LPSelectRows (coverPreRows 10 5 255 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [258, 259] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind1Chunk14_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind1Chunk14, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind1Chunk14_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind1Row258_sub : n41SharedS10A6L5StarR255J229T4Kind1Row258 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk14_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row258_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row259_sub : n41SharedS10A6L5StarR255J229T4Kind1Row259 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row259_sub
end ProofLab.Erdos1011N41
