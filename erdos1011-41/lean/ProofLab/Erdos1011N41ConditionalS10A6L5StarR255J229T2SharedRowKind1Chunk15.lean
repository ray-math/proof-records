import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row242 : Erdos1011Row := ⟨[(2072, (1 : Int)), (1048, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row243 : Erdos1011Row := ⟨[(2084, (1 : Int)), (1060, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row244 : Erdos1011Row := ⟨[(2085, (1 : Int)), (1061, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row245 : Erdos1011Row := ⟨[(2086, (1 : Int)), (1062, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row246 : Erdos1011Row := ⟨[(2088, (1 : Int)), (1064, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row247 : Erdos1011Row := ⟨[(2089, (1 : Int)), (1065, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row248 : Erdos1011Row := ⟨[(2092, (1 : Int)), (1068, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row249 : Erdos1011Row := ⟨[(2093, (1 : Int)), (1069, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row250 : Erdos1011Row := ⟨[(2094, (1 : Int)), (1070, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row251 : Erdos1011Row := ⟨[(2100, (1 : Int)), (1076, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row252 : Erdos1011Row := ⟨[(2102, (1 : Int)), (1078, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row253 : Erdos1011Row := ⟨[(2104, (1 : Int)), (1080, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind1Row242,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row243,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row244,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row245,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row246,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row247,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row248,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row249,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row250,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row251,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row252,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row253]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row242_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row242 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row242_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row243_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row243 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row243_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row244_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row244 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row244_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row245_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row245 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row245_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row246_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row246 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row246_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row247_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row247 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row247_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row248_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row248 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row248_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row249_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row249 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row249_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row250_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row250 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row250_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row251_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row251 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row251_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row252_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row252 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row252_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row253_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row253 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row253_sub
end ProofLab.Erdos1011N41
