import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind1Row263 : Erdos1011Row := ⟨[(2006, (1 : Int)), (982, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row264 : Erdos1011Row := ⟨[(2008, (1 : Int)), (984, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row266 : Erdos1011Row := ⟨[(2021, (1 : Int)), (997, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row268 : Erdos1011Row := ⟨[(2024, (1 : Int)), (1000, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row269 : Erdos1011Row := ⟨[(2025, (1 : Int)), (1001, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row271 : Erdos1011Row := ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row274 : Erdos1011Row := ⟨[(2038, (1 : Int)), (1014, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row275 : Erdos1011Row := ⟨[(2040, (1 : Int)), (1016, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row276 : Erdos1011Row := ⟨[(2052, (1 : Int)), (1028, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row277 : Erdos1011Row := ⟨[(2053, (1 : Int)), (1029, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row278 : Erdos1011Row := ⟨[(2054, (1 : Int)), (1030, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row279 : Erdos1011Row := ⟨[(2056, (1 : Int)), (1032, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind1Chunk14 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind1Row263,n41SharedS10A6L5StarR127J101T4Kind1Row264,n41SharedS10A6L5StarR127J101T4Kind1Row266,n41SharedS10A6L5StarR127J101T4Kind1Row268,n41SharedS10A6L5StarR127J101T4Kind1Row269,n41SharedS10A6L5StarR127J101T4Kind1Row271,n41SharedS10A6L5StarR127J101T4Kind1Row274,n41SharedS10A6L5StarR127J101T4Kind1Row275,n41SharedS10A6L5StarR127J101T4Kind1Row276,n41SharedS10A6L5StarR127J101T4Kind1Row277,n41SharedS10A6L5StarR127J101T4Kind1Row278,n41SharedS10A6L5StarR127J101T4Kind1Row279]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind1Chunk14_eq : n41SharedS10A6L5StarR127J101T4Kind1Chunk14 = erdos1011LPSelectRows (coverPreRows 10 5 127 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [263, 264, 266, 268, 269, 271, 274, 275, 276, 277, 278, 279] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind1Chunk14_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind1Chunk14, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind1Chunk14_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind1Row263_sub : n41SharedS10A6L5StarR127J101T4Kind1Row263 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk14_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row263_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row264_sub : n41SharedS10A6L5StarR127J101T4Kind1Row264 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row264_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row266_sub : n41SharedS10A6L5StarR127J101T4Kind1Row266 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row266_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row268_sub : n41SharedS10A6L5StarR127J101T4Kind1Row268 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row268_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row269_sub : n41SharedS10A6L5StarR127J101T4Kind1Row269 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row269_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row271_sub : n41SharedS10A6L5StarR127J101T4Kind1Row271 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row271_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row274_sub : n41SharedS10A6L5StarR127J101T4Kind1Row274 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row274_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row275_sub : n41SharedS10A6L5StarR127J101T4Kind1Row275 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row275_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row276_sub : n41SharedS10A6L5StarR127J101T4Kind1Row276 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row276_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row277_sub : n41SharedS10A6L5StarR127J101T4Kind1Row277 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row277_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row278_sub : n41SharedS10A6L5StarR127J101T4Kind1Row278 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row278_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row279_sub : n41SharedS10A6L5StarR127J101T4Kind1Row279 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row279_sub
end ProofLab.Erdos1011N41
