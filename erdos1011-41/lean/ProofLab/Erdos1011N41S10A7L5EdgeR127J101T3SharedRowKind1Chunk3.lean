import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind1Row263 : Erdos1011Row := ⟨[(2006, (1 : Int)), (982, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row283 : Erdos1011Row := ⟨[(2062, (1 : Int)), (1038, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row285 : Erdos1011Row := ⟨[(2070, (1 : Int)), (1046, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row294 : Erdos1011Row := ⟨[(2094, (1 : Int)), (1070, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row296 : Erdos1011Row := ⟨[(2102, (1 : Int)), (1078, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row305 : Erdos1011Row := ⟨[(2126, (1 : Int)), (1102, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row307 : Erdos1011Row := ⟨[(2134, (1 : Int)), (1110, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind1Chunk3 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind1Row263,n41SharedS10A7L5EdgeR127J101T3Kind1Row283,n41SharedS10A7L5EdgeR127J101T3Kind1Row285,n41SharedS10A7L5EdgeR127J101T3Kind1Row294,n41SharedS10A7L5EdgeR127J101T3Kind1Row296,n41SharedS10A7L5EdgeR127J101T3Kind1Row305,n41SharedS10A7L5EdgeR127J101T3Kind1Row307]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Chunk3_eq : n41SharedS10A7L5EdgeR127J101T3Kind1Chunk3 = erdos1011LPSelectRows (coverPreRows 10 5 127 3 (erdos1011CapUniverse 10 5 7) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 7 127)) [263, 283, 285, 294, 296, 305, 307] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Chunk3_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind1Chunk3, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind1Chunk3_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row263_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row263 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row263_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row283_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row283 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row283_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row285_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row285 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row285_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row294_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row294 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row294_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row296_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row296 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row296_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row305_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row305 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row305_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row307_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row307 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row307_sub
end ProofLab.Erdos1011N41
