import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind1Row235 : Erdos1011Row := ⟨[(1928, (1 : Int)), (904, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row236 : Erdos1011Row := ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row237 : Erdos1011Row := ⟨[(1932, (1 : Int)), (908, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row238 : Erdos1011Row := ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row239 : Erdos1011Row := ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row240 : Erdos1011Row := ⟨[(1940, (1 : Int)), (916, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row241 : Erdos1011Row := ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row242 : Erdos1011Row := ⟨[(1944, (1 : Int)), (920, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row244 : Erdos1011Row := ⟨[(1957, (1 : Int)), (933, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row245 : Erdos1011Row := ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row246 : Erdos1011Row := ⟨[(1960, (1 : Int)), (936, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row247 : Erdos1011Row := ⟨[(1961, (1 : Int)), (937, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind1Chunk16 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind1Row235,n41SharedS10A6L5StarR127J101T2Kind1Row236,n41SharedS10A6L5StarR127J101T2Kind1Row237,n41SharedS10A6L5StarR127J101T2Kind1Row238,n41SharedS10A6L5StarR127J101T2Kind1Row239,n41SharedS10A6L5StarR127J101T2Kind1Row240,n41SharedS10A6L5StarR127J101T2Kind1Row241,n41SharedS10A6L5StarR127J101T2Kind1Row242,n41SharedS10A6L5StarR127J101T2Kind1Row244,n41SharedS10A6L5StarR127J101T2Kind1Row245,n41SharedS10A6L5StarR127J101T2Kind1Row246,n41SharedS10A6L5StarR127J101T2Kind1Row247]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind1Chunk16_eq : n41SharedS10A6L5StarR127J101T2Kind1Chunk16 = erdos1011LPSelectRows (coverPreRows 10 5 127 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [235, 236, 237, 238, 239, 240, 241, 242, 244, 245, 246, 247] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind1Chunk16_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind1Chunk16, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind1Chunk16_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind1Row235_sub : n41SharedS10A6L5StarR127J101T2Kind1Row235 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk16_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row235_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row236_sub : n41SharedS10A6L5StarR127J101T2Kind1Row236 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk16_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row236_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row237_sub : n41SharedS10A6L5StarR127J101T2Kind1Row237 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row237_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row238_sub : n41SharedS10A6L5StarR127J101T2Kind1Row238 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row238_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row239_sub : n41SharedS10A6L5StarR127J101T2Kind1Row239 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row239_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row240_sub : n41SharedS10A6L5StarR127J101T2Kind1Row240 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row240_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row241_sub : n41SharedS10A6L5StarR127J101T2Kind1Row241 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row241_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row242_sub : n41SharedS10A6L5StarR127J101T2Kind1Row242 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row242_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row244_sub : n41SharedS10A6L5StarR127J101T2Kind1Row244 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row244_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row245_sub : n41SharedS10A6L5StarR127J101T2Kind1Row245 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row245_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row246_sub : n41SharedS10A6L5StarR127J101T2Kind1Row246 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row246_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row247_sub : n41SharedS10A6L5StarR127J101T2Kind1Row247 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row247_sub
end ProofLab.Erdos1011N41
