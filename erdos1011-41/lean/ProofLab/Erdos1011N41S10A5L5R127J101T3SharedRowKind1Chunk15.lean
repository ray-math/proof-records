import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind1Row225 : Erdos1011Row := ⟨[(1928, (1 : Int)), (904, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row226 : Erdos1011Row := ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row227 : Erdos1011Row := ⟨[(1932, (1 : Int)), (908, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row228 : Erdos1011Row := ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row229 : Erdos1011Row := ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row230 : Erdos1011Row := ⟨[(1940, (1 : Int)), (916, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row231 : Erdos1011Row := ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row232 : Erdos1011Row := ⟨[(1944, (1 : Int)), (920, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row233 : Erdos1011Row := ⟨[(1956, (1 : Int)), (932, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row234 : Erdos1011Row := ⟨[(1957, (1 : Int)), (933, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row235 : Erdos1011Row := ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row236 : Erdos1011Row := ⟨[(1960, (1 : Int)), (936, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind1Chunk15 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind1Row225,n41SharedS10A5L5R127J101T3Kind1Row226,n41SharedS10A5L5R127J101T3Kind1Row227,n41SharedS10A5L5R127J101T3Kind1Row228,n41SharedS10A5L5R127J101T3Kind1Row229,n41SharedS10A5L5R127J101T3Kind1Row230,n41SharedS10A5L5R127J101T3Kind1Row231,n41SharedS10A5L5R127J101T3Kind1Row232,n41SharedS10A5L5R127J101T3Kind1Row233,n41SharedS10A5L5R127J101T3Kind1Row234,n41SharedS10A5L5R127J101T3Kind1Row235,n41SharedS10A5L5R127J101T3Kind1Row236]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind1Chunk15_eq : n41SharedS10A5L5R127J101T3Kind1Chunk15 = erdos1011LPSelectRows (coverPreRows 10 5 127 3 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind1Chunk15_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind1Chunk15, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind1Chunk15_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind1Row225_sub : n41SharedS10A5L5R127J101T3Kind1Row225 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk15_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind1Row225_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row226_sub : n41SharedS10A5L5R127J101T3Kind1Row226 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind1Row226_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row227_sub : n41SharedS10A5L5R127J101T3Kind1Row227 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row227_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row228_sub : n41SharedS10A5L5R127J101T3Kind1Row228 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row228_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row229_sub : n41SharedS10A5L5R127J101T3Kind1Row229 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row229_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row230_sub : n41SharedS10A5L5R127J101T3Kind1Row230 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row230_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row231_sub : n41SharedS10A5L5R127J101T3Kind1Row231 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row231_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row232_sub : n41SharedS10A5L5R127J101T3Kind1Row232 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row232_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row233_sub : n41SharedS10A5L5R127J101T3Kind1Row233 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row233_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row234_sub : n41SharedS10A5L5R127J101T3Kind1Row234 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row234_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row235_sub : n41SharedS10A5L5R127J101T3Kind1Row235 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row235_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row236_sub : n41SharedS10A5L5R127J101T3Kind1Row236 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row236_sub
end ProofLab.Erdos1011N41
