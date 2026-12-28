import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind1Row279 : Erdos1011Row := ⟨[(2056, (1 : Int)), (1032, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row280 : Erdos1011Row := ⟨[(2057, (1 : Int)), (1033, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row281 : Erdos1011Row := ⟨[(2060, (1 : Int)), (1036, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row282 : Erdos1011Row := ⟨[(2061, (1 : Int)), (1037, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row283 : Erdos1011Row := ⟨[(2062, (1 : Int)), (1038, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row284 : Erdos1011Row := ⟨[(2068, (1 : Int)), (1044, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row285 : Erdos1011Row := ⟨[(2070, (1 : Int)), (1046, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row286 : Erdos1011Row := ⟨[(2072, (1 : Int)), (1048, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row287 : Erdos1011Row := ⟨[(2084, (1 : Int)), (1060, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row288 : Erdos1011Row := ⟨[(2085, (1 : Int)), (1061, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row289 : Erdos1011Row := ⟨[(2086, (1 : Int)), (1062, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row290 : Erdos1011Row := ⟨[(2088, (1 : Int)), (1064, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind1Chunk19 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind1Row279,n41SharedS10A6L5StarR127J101T3Kind1Row280,n41SharedS10A6L5StarR127J101T3Kind1Row281,n41SharedS10A6L5StarR127J101T3Kind1Row282,n41SharedS10A6L5StarR127J101T3Kind1Row283,n41SharedS10A6L5StarR127J101T3Kind1Row284,n41SharedS10A6L5StarR127J101T3Kind1Row285,n41SharedS10A6L5StarR127J101T3Kind1Row286,n41SharedS10A6L5StarR127J101T3Kind1Row287,n41SharedS10A6L5StarR127J101T3Kind1Row288,n41SharedS10A6L5StarR127J101T3Kind1Row289,n41SharedS10A6L5StarR127J101T3Kind1Row290]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind1Chunk19_eq : n41SharedS10A6L5StarR127J101T3Kind1Chunk19 = erdos1011LPSelectRows (coverPreRows 10 5 127 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind1Chunk19_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind1Chunk19, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind1Chunk19_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind1Row279_sub : n41SharedS10A6L5StarR127J101T3Kind1Row279 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk19_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row279_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row280_sub : n41SharedS10A6L5StarR127J101T3Kind1Row280 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row280_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row281_sub : n41SharedS10A6L5StarR127J101T3Kind1Row281 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row281_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row282_sub : n41SharedS10A6L5StarR127J101T3Kind1Row282 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row282_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row283_sub : n41SharedS10A6L5StarR127J101T3Kind1Row283 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row283_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row284_sub : n41SharedS10A6L5StarR127J101T3Kind1Row284 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row284_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row285_sub : n41SharedS10A6L5StarR127J101T3Kind1Row285 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row285_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row286_sub : n41SharedS10A6L5StarR127J101T3Kind1Row286 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row286_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row287_sub : n41SharedS10A6L5StarR127J101T3Kind1Row287 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row287_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row288_sub : n41SharedS10A6L5StarR127J101T3Kind1Row288 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row288_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row289_sub : n41SharedS10A6L5StarR127J101T3Kind1Row289 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row289_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row290_sub : n41SharedS10A6L5StarR127J101T3Kind1Row290 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row290_sub
end ProofLab.Erdos1011N41
