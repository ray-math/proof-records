import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind1Row228 : Erdos1011Row := ⟨[(2030, (1 : Int)), (1006, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row229 : Erdos1011Row := ⟨[(2036, (1 : Int)), (1012, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row230 : Erdos1011Row := ⟨[(2038, (1 : Int)), (1014, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row231 : Erdos1011Row := ⟨[(2040, (1 : Int)), (1016, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row234 : Erdos1011Row := ⟨[(2054, (1 : Int)), (1030, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row235 : Erdos1011Row := ⟨[(2056, (1 : Int)), (1032, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row236 : Erdos1011Row := ⟨[(2057, (1 : Int)), (1033, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row237 : Erdos1011Row := ⟨[(2060, (1 : Int)), (1036, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row238 : Erdos1011Row := ⟨[(2061, (1 : Int)), (1037, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row239 : Erdos1011Row := ⟨[(2062, (1 : Int)), (1038, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row240 : Erdos1011Row := ⟨[(2068, (1 : Int)), (1044, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row241 : Erdos1011Row := ⟨[(2070, (1 : Int)), (1046, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind1Chunk12 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind1Row228,n41SharedS10A6L5StarR255J229T4Kind1Row229,n41SharedS10A6L5StarR255J229T4Kind1Row230,n41SharedS10A6L5StarR255J229T4Kind1Row231,n41SharedS10A6L5StarR255J229T4Kind1Row234,n41SharedS10A6L5StarR255J229T4Kind1Row235,n41SharedS10A6L5StarR255J229T4Kind1Row236,n41SharedS10A6L5StarR255J229T4Kind1Row237,n41SharedS10A6L5StarR255J229T4Kind1Row238,n41SharedS10A6L5StarR255J229T4Kind1Row239,n41SharedS10A6L5StarR255J229T4Kind1Row240,n41SharedS10A6L5StarR255J229T4Kind1Row241]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind1Chunk12_eq : n41SharedS10A6L5StarR255J229T4Kind1Chunk12 = erdos1011LPSelectRows (coverPreRows 10 5 255 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [228, 229, 230, 231, 234, 235, 236, 237, 238, 239, 240, 241] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind1Chunk12_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind1Chunk12, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind1Chunk12_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind1Row228_sub : n41SharedS10A6L5StarR255J229T4Kind1Row228 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk12_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row228_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row229_sub : n41SharedS10A6L5StarR255J229T4Kind1Row229 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row229_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row230_sub : n41SharedS10A6L5StarR255J229T4Kind1Row230 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row230_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row231_sub : n41SharedS10A6L5StarR255J229T4Kind1Row231 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row231_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row234_sub : n41SharedS10A6L5StarR255J229T4Kind1Row234 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row234_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row235_sub : n41SharedS10A6L5StarR255J229T4Kind1Row235 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row235_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row236_sub : n41SharedS10A6L5StarR255J229T4Kind1Row236 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row236_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row237_sub : n41SharedS10A6L5StarR255J229T4Kind1Row237 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row237_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row238_sub : n41SharedS10A6L5StarR255J229T4Kind1Row238 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row238_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row239_sub : n41SharedS10A6L5StarR255J229T4Kind1Row239 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row239_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row240_sub : n41SharedS10A6L5StarR255J229T4Kind1Row240 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row240_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row241_sub : n41SharedS10A6L5StarR255J229T4Kind1Row241 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row241_sub
end ProofLab.Erdos1011N41
