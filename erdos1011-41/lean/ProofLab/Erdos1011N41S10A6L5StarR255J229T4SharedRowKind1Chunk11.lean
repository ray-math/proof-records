import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind1Row213 : Erdos1011Row := ⟨[(1992, (1 : Int)), (968, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row214 : Erdos1011Row := ⟨[(1993, (1 : Int)), (969, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row215 : Erdos1011Row := ⟨[(1996, (1 : Int)), (972, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row216 : Erdos1011Row := ⟨[(1997, (1 : Int)), (973, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row217 : Erdos1011Row := ⟨[(1998, (1 : Int)), (974, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row218 : Erdos1011Row := ⟨[(2004, (1 : Int)), (980, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row219 : Erdos1011Row := ⟨[(2006, (1 : Int)), (982, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row220 : Erdos1011Row := ⟨[(2008, (1 : Int)), (984, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row224 : Erdos1011Row := ⟨[(2024, (1 : Int)), (1000, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row225 : Erdos1011Row := ⟨[(2025, (1 : Int)), (1001, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row226 : Erdos1011Row := ⟨[(2028, (1 : Int)), (1004, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row227 : Erdos1011Row := ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind1Chunk11 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind1Row213,n41SharedS10A6L5StarR255J229T4Kind1Row214,n41SharedS10A6L5StarR255J229T4Kind1Row215,n41SharedS10A6L5StarR255J229T4Kind1Row216,n41SharedS10A6L5StarR255J229T4Kind1Row217,n41SharedS10A6L5StarR255J229T4Kind1Row218,n41SharedS10A6L5StarR255J229T4Kind1Row219,n41SharedS10A6L5StarR255J229T4Kind1Row220,n41SharedS10A6L5StarR255J229T4Kind1Row224,n41SharedS10A6L5StarR255J229T4Kind1Row225,n41SharedS10A6L5StarR255J229T4Kind1Row226,n41SharedS10A6L5StarR255J229T4Kind1Row227]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind1Chunk11_eq : n41SharedS10A6L5StarR255J229T4Kind1Chunk11 = erdos1011LPSelectRows (coverPreRows 10 5 255 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [213, 214, 215, 216, 217, 218, 219, 220, 224, 225, 226, 227] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind1Chunk11_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind1Chunk11, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind1Chunk11_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind1Row213_sub : n41SharedS10A6L5StarR255J229T4Kind1Row213 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk11_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row213_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row214_sub : n41SharedS10A6L5StarR255J229T4Kind1Row214 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row214_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row215_sub : n41SharedS10A6L5StarR255J229T4Kind1Row215 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row215_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row216_sub : n41SharedS10A6L5StarR255J229T4Kind1Row216 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row216_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row217_sub : n41SharedS10A6L5StarR255J229T4Kind1Row217 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row217_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row218_sub : n41SharedS10A6L5StarR255J229T4Kind1Row218 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row218_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row219_sub : n41SharedS10A6L5StarR255J229T4Kind1Row219 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row219_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row220_sub : n41SharedS10A6L5StarR255J229T4Kind1Row220 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row220_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row224_sub : n41SharedS10A6L5StarR255J229T4Kind1Row224 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row224_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row225_sub : n41SharedS10A6L5StarR255J229T4Kind1Row225 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row225_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row226_sub : n41SharedS10A6L5StarR255J229T4Kind1Row226 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row226_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row227_sub : n41SharedS10A6L5StarR255J229T4Kind1Row227 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row227_sub
end ProofLab.Erdos1011N41
