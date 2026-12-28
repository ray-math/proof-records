import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind1Row95 : Erdos1011Row := ⟨[(1901, (1 : Int)), (877, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row99 : Erdos1011Row := ⟨[(1912, (1 : Int)), (888, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row100 : Erdos1011Row := ⟨[(1924, (1 : Int)), (900, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row101 : Erdos1011Row := ⟨[(1925, (1 : Int)), (901, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row102 : Erdos1011Row := ⟨[(1926, (1 : Int)), (902, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row103 : Erdos1011Row := ⟨[(1928, (1 : Int)), (904, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row104 : Erdos1011Row := ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row105 : Erdos1011Row := ⟨[(1932, (1 : Int)), (908, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row106 : Erdos1011Row := ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row107 : Erdos1011Row := ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row108 : Erdos1011Row := ⟨[(1940, (1 : Int)), (916, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row109 : Erdos1011Row := ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind1Chunk4 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind1Row95,n41SharedS10A6L5StarR511J229T2Kind1Row99,n41SharedS10A6L5StarR511J229T2Kind1Row100,n41SharedS10A6L5StarR511J229T2Kind1Row101,n41SharedS10A6L5StarR511J229T2Kind1Row102,n41SharedS10A6L5StarR511J229T2Kind1Row103,n41SharedS10A6L5StarR511J229T2Kind1Row104,n41SharedS10A6L5StarR511J229T2Kind1Row105,n41SharedS10A6L5StarR511J229T2Kind1Row106,n41SharedS10A6L5StarR511J229T2Kind1Row107,n41SharedS10A6L5StarR511J229T2Kind1Row108,n41SharedS10A6L5StarR511J229T2Kind1Row109]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind1Chunk4_eq : n41SharedS10A6L5StarR511J229T2Kind1Chunk4 = erdos1011LPSelectRows (coverPreRows 10 5 511 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 511)) [95, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind1Chunk4_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind1Chunk4, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind1Chunk4_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind1Row95_sub : n41SharedS10A6L5StarR511J229T2Kind1Row95 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row95_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row99_sub : n41SharedS10A6L5StarR511J229T2Kind1Row99 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row99_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row100_sub : n41SharedS10A6L5StarR511J229T2Kind1Row100 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row100_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row101_sub : n41SharedS10A6L5StarR511J229T2Kind1Row101 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row101_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row102_sub : n41SharedS10A6L5StarR511J229T2Kind1Row102 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row102_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row103_sub : n41SharedS10A6L5StarR511J229T2Kind1Row103 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row103_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row104_sub : n41SharedS10A6L5StarR511J229T2Kind1Row104 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row104_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row105_sub : n41SharedS10A6L5StarR511J229T2Kind1Row105 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row105_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row106_sub : n41SharedS10A6L5StarR511J229T2Kind1Row106 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row106_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row107_sub : n41SharedS10A6L5StarR511J229T2Kind1Row107 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row107_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row108_sub : n41SharedS10A6L5StarR511J229T2Kind1Row108 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row108_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row109_sub : n41SharedS10A6L5StarR511J229T2Kind1Row109 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row109_sub
end ProofLab.Erdos1011N41
