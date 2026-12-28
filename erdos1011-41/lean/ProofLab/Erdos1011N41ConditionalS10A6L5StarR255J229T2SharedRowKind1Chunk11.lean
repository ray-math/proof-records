import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row192 : Erdos1011Row := ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row193 : Erdos1011Row := ⟨[(1932, (1 : Int)), (908, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row194 : Erdos1011Row := ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row195 : Erdos1011Row := ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row196 : Erdos1011Row := ⟨[(1940, (1 : Int)), (916, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row197 : Erdos1011Row := ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row198 : Erdos1011Row := ⟨[(1944, (1 : Int)), (920, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row200 : Erdos1011Row := ⟨[(1957, (1 : Int)), (933, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row201 : Erdos1011Row := ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row202 : Erdos1011Row := ⟨[(1960, (1 : Int)), (936, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row203 : Erdos1011Row := ⟨[(1961, (1 : Int)), (937, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row204 : Erdos1011Row := ⟨[(1964, (1 : Int)), (940, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind1Row192,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row193,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row194,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row195,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row196,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row197,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row198,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row200,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row201,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row202,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row203,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row204]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [192, 193, 194, 195, 196, 197, 198, 200, 201, 202, 203, 204] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row192_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row192 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row192_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row193_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row193 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row193_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row194_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row194 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row194_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row195_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row195 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row195_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row196_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row196 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row196_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row197_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row197 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row197_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row198_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row198 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row198_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row200_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row200 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row200_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row201_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row201 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row201_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row202_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row202 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row202_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row203_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row203 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row203_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row204_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row204 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row204_sub
end ProofLab.Erdos1011N41
