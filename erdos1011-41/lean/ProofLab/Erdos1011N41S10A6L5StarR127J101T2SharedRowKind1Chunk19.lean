import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind1Row274 : Erdos1011Row := ⟨[(2038, (1 : Int)), (1014, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row275 : Erdos1011Row := ⟨[(2040, (1 : Int)), (1016, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row276 : Erdos1011Row := ⟨[(2052, (1 : Int)), (1028, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row277 : Erdos1011Row := ⟨[(2053, (1 : Int)), (1029, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row278 : Erdos1011Row := ⟨[(2054, (1 : Int)), (1030, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row279 : Erdos1011Row := ⟨[(2056, (1 : Int)), (1032, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row280 : Erdos1011Row := ⟨[(2057, (1 : Int)), (1033, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row281 : Erdos1011Row := ⟨[(2060, (1 : Int)), (1036, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row282 : Erdos1011Row := ⟨[(2061, (1 : Int)), (1037, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row283 : Erdos1011Row := ⟨[(2062, (1 : Int)), (1038, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row284 : Erdos1011Row := ⟨[(2068, (1 : Int)), (1044, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row285 : Erdos1011Row := ⟨[(2070, (1 : Int)), (1046, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind1Chunk19 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind1Row274,n41SharedS10A6L5StarR127J101T2Kind1Row275,n41SharedS10A6L5StarR127J101T2Kind1Row276,n41SharedS10A6L5StarR127J101T2Kind1Row277,n41SharedS10A6L5StarR127J101T2Kind1Row278,n41SharedS10A6L5StarR127J101T2Kind1Row279,n41SharedS10A6L5StarR127J101T2Kind1Row280,n41SharedS10A6L5StarR127J101T2Kind1Row281,n41SharedS10A6L5StarR127J101T2Kind1Row282,n41SharedS10A6L5StarR127J101T2Kind1Row283,n41SharedS10A6L5StarR127J101T2Kind1Row284,n41SharedS10A6L5StarR127J101T2Kind1Row285]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind1Chunk19_eq : n41SharedS10A6L5StarR127J101T2Kind1Chunk19 = erdos1011LPSelectRows (coverPreRows 10 5 127 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind1Chunk19_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind1Chunk19, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind1Chunk19_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind1Row274_sub : n41SharedS10A6L5StarR127J101T2Kind1Row274 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk19_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row274_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row275_sub : n41SharedS10A6L5StarR127J101T2Kind1Row275 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row275_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row276_sub : n41SharedS10A6L5StarR127J101T2Kind1Row276 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row276_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row277_sub : n41SharedS10A6L5StarR127J101T2Kind1Row277 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row277_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row278_sub : n41SharedS10A6L5StarR127J101T2Kind1Row278 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row278_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row279_sub : n41SharedS10A6L5StarR127J101T2Kind1Row279 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row279_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row280_sub : n41SharedS10A6L5StarR127J101T2Kind1Row280 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row280_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row281_sub : n41SharedS10A6L5StarR127J101T2Kind1Row281 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row281_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row282_sub : n41SharedS10A6L5StarR127J101T2Kind1Row282 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row282_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row283_sub : n41SharedS10A6L5StarR127J101T2Kind1Row283 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row283_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row284_sub : n41SharedS10A6L5StarR127J101T2Kind1Row284 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row284_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row285_sub : n41SharedS10A6L5StarR127J101T2Kind1Row285 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row285_sub
end ProofLab.Erdos1011N41
