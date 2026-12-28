import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind1Row206 : Erdos1011Row := ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row207 : Erdos1011Row := ⟨[(1932, (1 : Int)), (908, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row208 : Erdos1011Row := ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row209 : Erdos1011Row := ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row211 : Erdos1011Row := ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row214 : Erdos1011Row := ⟨[(1957, (1 : Int)), (933, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row217 : Erdos1011Row := ⟨[(1961, (1 : Int)), (937, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row218 : Erdos1011Row := ⟨[(1964, (1 : Int)), (940, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row219 : Erdos1011Row := ⟨[(1965, (1 : Int)), (941, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row220 : Erdos1011Row := ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row222 : Erdos1011Row := ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row225 : Erdos1011Row := ⟨[(1989, (1 : Int)), (965, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind1Chunk9 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind1Row206,n41SharedS10A5L5R253J101T4Kind1Row207,n41SharedS10A5L5R253J101T4Kind1Row208,n41SharedS10A5L5R253J101T4Kind1Row209,n41SharedS10A5L5R253J101T4Kind1Row211,n41SharedS10A5L5R253J101T4Kind1Row214,n41SharedS10A5L5R253J101T4Kind1Row217,n41SharedS10A5L5R253J101T4Kind1Row218,n41SharedS10A5L5R253J101T4Kind1Row219,n41SharedS10A5L5R253J101T4Kind1Row220,n41SharedS10A5L5R253J101T4Kind1Row222,n41SharedS10A5L5R253J101T4Kind1Row225]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind1Chunk9_eq : n41SharedS10A5L5R253J101T4Kind1Chunk9 = erdos1011LPSelectRows (coverPreRows 10 5 253 4 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 253)) [206, 207, 208, 209, 211, 214, 217, 218, 219, 220, 222, 225] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind1Chunk9_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind1Chunk9, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind1Chunk9_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind1Row206_sub : n41SharedS10A5L5R253J101T4Kind1Row206 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk9_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind1Row206_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row207_sub : n41SharedS10A5L5R253J101T4Kind1Row207 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind1Row207_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row208_sub : n41SharedS10A5L5R253J101T4Kind1Row208 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row208_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row209_sub : n41SharedS10A5L5R253J101T4Kind1Row209 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row209_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row211_sub : n41SharedS10A5L5R253J101T4Kind1Row211 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row211_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row214_sub : n41SharedS10A5L5R253J101T4Kind1Row214 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row214_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row217_sub : n41SharedS10A5L5R253J101T4Kind1Row217 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row217_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row218_sub : n41SharedS10A5L5R253J101T4Kind1Row218 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row218_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row219_sub : n41SharedS10A5L5R253J101T4Kind1Row219 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row219_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row220_sub : n41SharedS10A5L5R253J101T4Kind1Row220 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row220_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row222_sub : n41SharedS10A5L5R253J101T4Kind1Row222 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row222_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row225_sub : n41SharedS10A5L5R253J101T4Kind1Row225 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row225_sub
end ProofLab.Erdos1011N41
