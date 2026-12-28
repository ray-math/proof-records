import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind1Row110 : Erdos1011Row := ⟨[(1944, (1 : Int)), (920, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row112 : Erdos1011Row := ⟨[(1957, (1 : Int)), (933, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row113 : Erdos1011Row := ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row114 : Erdos1011Row := ⟨[(1960, (1 : Int)), (936, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row115 : Erdos1011Row := ⟨[(1961, (1 : Int)), (937, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row116 : Erdos1011Row := ⟨[(1964, (1 : Int)), (940, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row117 : Erdos1011Row := ⟨[(1965, (1 : Int)), (941, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row118 : Erdos1011Row := ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row119 : Erdos1011Row := ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row120 : Erdos1011Row := ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row121 : Erdos1011Row := ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row122 : Erdos1011Row := ⟨[(1988, (1 : Int)), (964, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind1Chunk5 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind1Row110,n41SharedS10A6L5StarR511J229T2Kind1Row112,n41SharedS10A6L5StarR511J229T2Kind1Row113,n41SharedS10A6L5StarR511J229T2Kind1Row114,n41SharedS10A6L5StarR511J229T2Kind1Row115,n41SharedS10A6L5StarR511J229T2Kind1Row116,n41SharedS10A6L5StarR511J229T2Kind1Row117,n41SharedS10A6L5StarR511J229T2Kind1Row118,n41SharedS10A6L5StarR511J229T2Kind1Row119,n41SharedS10A6L5StarR511J229T2Kind1Row120,n41SharedS10A6L5StarR511J229T2Kind1Row121,n41SharedS10A6L5StarR511J229T2Kind1Row122]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind1Chunk5_eq : n41SharedS10A6L5StarR511J229T2Kind1Chunk5 = erdos1011LPSelectRows (coverPreRows 10 5 511 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 511)) [110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind1Chunk5_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind1Chunk5, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind1Chunk5_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind1Row110_sub : n41SharedS10A6L5StarR511J229T2Kind1Row110 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row110_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row112_sub : n41SharedS10A6L5StarR511J229T2Kind1Row112 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row112_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row113_sub : n41SharedS10A6L5StarR511J229T2Kind1Row113 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row113_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row114_sub : n41SharedS10A6L5StarR511J229T2Kind1Row114 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row114_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row115_sub : n41SharedS10A6L5StarR511J229T2Kind1Row115 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row115_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row116_sub : n41SharedS10A6L5StarR511J229T2Kind1Row116 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row116_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row117_sub : n41SharedS10A6L5StarR511J229T2Kind1Row117 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row117_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row118_sub : n41SharedS10A6L5StarR511J229T2Kind1Row118 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row118_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row119_sub : n41SharedS10A6L5StarR511J229T2Kind1Row119 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row119_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row120_sub : n41SharedS10A6L5StarR511J229T2Kind1Row120 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row120_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row121_sub : n41SharedS10A6L5StarR511J229T2Kind1Row121 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row121_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row122_sub : n41SharedS10A6L5StarR511J229T2Kind1Row122 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row122_sub
end ProofLab.Erdos1011N41
