import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind1Row230 : Erdos1011Row := ⟨[(1940, (1 : Int)), (916, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row231 : Erdos1011Row := ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row232 : Erdos1011Row := ⟨[(1944, (1 : Int)), (920, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row233 : Erdos1011Row := ⟨[(1956, (1 : Int)), (932, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row234 : Erdos1011Row := ⟨[(1957, (1 : Int)), (933, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row235 : Erdos1011Row := ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row236 : Erdos1011Row := ⟨[(1960, (1 : Int)), (936, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row237 : Erdos1011Row := ⟨[(1961, (1 : Int)), (937, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row238 : Erdos1011Row := ⟨[(1964, (1 : Int)), (940, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row239 : Erdos1011Row := ⟨[(1965, (1 : Int)), (941, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row240 : Erdos1011Row := ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row241 : Erdos1011Row := ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind1Chunk13 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind1Row230,n41SharedS10A5L5R127J101T2Kind1Row231,n41SharedS10A5L5R127J101T2Kind1Row232,n41SharedS10A5L5R127J101T2Kind1Row233,n41SharedS10A5L5R127J101T2Kind1Row234,n41SharedS10A5L5R127J101T2Kind1Row235,n41SharedS10A5L5R127J101T2Kind1Row236,n41SharedS10A5L5R127J101T2Kind1Row237,n41SharedS10A5L5R127J101T2Kind1Row238,n41SharedS10A5L5R127J101T2Kind1Row239,n41SharedS10A5L5R127J101T2Kind1Row240,n41SharedS10A5L5R127J101T2Kind1Row241]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind1Chunk13_eq : n41SharedS10A5L5R127J101T2Kind1Chunk13 = erdos1011LPSelectRows (coverPreRows 10 5 127 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind1Chunk13_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind1Chunk13, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind1Chunk13_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind1Row230_sub : n41SharedS10A5L5R127J101T2Kind1Row230 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk13_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind1Row230_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row231_sub : n41SharedS10A5L5R127J101T2Kind1Row231 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind1Row231_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row232_sub : n41SharedS10A5L5R127J101T2Kind1Row232 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row232_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row233_sub : n41SharedS10A5L5R127J101T2Kind1Row233 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row233_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row234_sub : n41SharedS10A5L5R127J101T2Kind1Row234 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row234_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row235_sub : n41SharedS10A5L5R127J101T2Kind1Row235 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row235_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row236_sub : n41SharedS10A5L5R127J101T2Kind1Row236 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row236_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row237_sub : n41SharedS10A5L5R127J101T2Kind1Row237 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row237_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row238_sub : n41SharedS10A5L5R127J101T2Kind1Row238 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row238_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row239_sub : n41SharedS10A5L5R127J101T2Kind1Row239 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row239_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row240_sub : n41SharedS10A5L5R127J101T2Kind1Row240 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row240_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row241_sub : n41SharedS10A5L5R127J101T2Kind1Row241 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row241_sub
end ProofLab.Erdos1011N41
