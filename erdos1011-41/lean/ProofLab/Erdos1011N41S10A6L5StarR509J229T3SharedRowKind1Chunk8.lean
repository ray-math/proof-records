import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind1Row148 : Erdos1011Row := ⟨[(1924, (1 : Int)), (900, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row149 : Erdos1011Row := ⟨[(1925, (1 : Int)), (901, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row150 : Erdos1011Row := ⟨[(1926, (1 : Int)), (902, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row151 : Erdos1011Row := ⟨[(1928, (1 : Int)), (904, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row152 : Erdos1011Row := ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row153 : Erdos1011Row := ⟨[(1932, (1 : Int)), (908, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row154 : Erdos1011Row := ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row155 : Erdos1011Row := ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row156 : Erdos1011Row := ⟨[(1940, (1 : Int)), (916, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row157 : Erdos1011Row := ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row158 : Erdos1011Row := ⟨[(1944, (1 : Int)), (920, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row160 : Erdos1011Row := ⟨[(1957, (1 : Int)), (933, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind1Chunk8 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind1Row148,n41SharedS10A6L5StarR509J229T3Kind1Row149,n41SharedS10A6L5StarR509J229T3Kind1Row150,n41SharedS10A6L5StarR509J229T3Kind1Row151,n41SharedS10A6L5StarR509J229T3Kind1Row152,n41SharedS10A6L5StarR509J229T3Kind1Row153,n41SharedS10A6L5StarR509J229T3Kind1Row154,n41SharedS10A6L5StarR509J229T3Kind1Row155,n41SharedS10A6L5StarR509J229T3Kind1Row156,n41SharedS10A6L5StarR509J229T3Kind1Row157,n41SharedS10A6L5StarR509J229T3Kind1Row158,n41SharedS10A6L5StarR509J229T3Kind1Row160]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind1Chunk8_eq : n41SharedS10A6L5StarR509J229T3Kind1Chunk8 = erdos1011LPSelectRows (coverPreRows 10 5 509 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 509)) [148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 160] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind1Chunk8_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind1Chunk8, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind1Chunk8_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind1Row148_sub : n41SharedS10A6L5StarR509J229T3Kind1Row148 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk8_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row148_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row149_sub : n41SharedS10A6L5StarR509J229T3Kind1Row149 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row149_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row150_sub : n41SharedS10A6L5StarR509J229T3Kind1Row150 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row150_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row151_sub : n41SharedS10A6L5StarR509J229T3Kind1Row151 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row151_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row152_sub : n41SharedS10A6L5StarR509J229T3Kind1Row152 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row152_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row153_sub : n41SharedS10A6L5StarR509J229T3Kind1Row153 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row153_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row154_sub : n41SharedS10A6L5StarR509J229T3Kind1Row154 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row154_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row155_sub : n41SharedS10A6L5StarR509J229T3Kind1Row155 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row155_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row156_sub : n41SharedS10A6L5StarR509J229T3Kind1Row156 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row156_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row157_sub : n41SharedS10A6L5StarR509J229T3Kind1Row157 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row157_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row158_sub : n41SharedS10A6L5StarR509J229T3Kind1Row158 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row158_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row160_sub : n41SharedS10A6L5StarR509J229T3Kind1Row160 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row160_sub
end ProofLab.Erdos1011N41
