import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row205 : Erdos1011Row := ⟨[(1965, (1 : Int)), (941, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row206 : Erdos1011Row := ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row207 : Erdos1011Row := ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row208 : Erdos1011Row := ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row209 : Erdos1011Row := ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row210 : Erdos1011Row := ⟨[(1988, (1 : Int)), (964, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row211 : Erdos1011Row := ⟨[(1989, (1 : Int)), (965, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row212 : Erdos1011Row := ⟨[(1990, (1 : Int)), (966, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row213 : Erdos1011Row := ⟨[(1992, (1 : Int)), (968, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row214 : Erdos1011Row := ⟨[(1993, (1 : Int)), (969, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row215 : Erdos1011Row := ⟨[(1996, (1 : Int)), (972, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row216 : Erdos1011Row := ⟨[(1997, (1 : Int)), (973, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind1Row205,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row206,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row207,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row208,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row209,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row210,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row211,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row212,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row213,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row214,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row215,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row216]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row205_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row205 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row205_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row206_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row206 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row206_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row207_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row207 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row207_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row208_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row208 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row208_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row209_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row209 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row209_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row210_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row210 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row210_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row211_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row211 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row211_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row212_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row212 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row212_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row213_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row213 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row213_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row214_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row214 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row214_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row215_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row215 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row215_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row216_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row216 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row216_sub
end ProofLab.Erdos1011N41
