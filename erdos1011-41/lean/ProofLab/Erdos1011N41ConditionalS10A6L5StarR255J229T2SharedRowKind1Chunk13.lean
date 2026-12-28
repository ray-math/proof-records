import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row217 : Erdos1011Row := ⟨[(1998, (1 : Int)), (974, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row218 : Erdos1011Row := ⟨[(2004, (1 : Int)), (980, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row219 : Erdos1011Row := ⟨[(2006, (1 : Int)), (982, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row220 : Erdos1011Row := ⟨[(2008, (1 : Int)), (984, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row222 : Erdos1011Row := ⟨[(2021, (1 : Int)), (997, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row223 : Erdos1011Row := ⟨[(2022, (1 : Int)), (998, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row224 : Erdos1011Row := ⟨[(2024, (1 : Int)), (1000, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row225 : Erdos1011Row := ⟨[(2025, (1 : Int)), (1001, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row226 : Erdos1011Row := ⟨[(2028, (1 : Int)), (1004, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row227 : Erdos1011Row := ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row228 : Erdos1011Row := ⟨[(2030, (1 : Int)), (1006, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row229 : Erdos1011Row := ⟨[(2036, (1 : Int)), (1012, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind1Row217,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row218,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row219,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row220,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row222,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row223,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row224,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row225,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row226,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row227,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row228,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row229]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [217, 218, 219, 220, 222, 223, 224, 225, 226, 227, 228, 229] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row217_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row217 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row217_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row218_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row218 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row218_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row219_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row219 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row219_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row220_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row220 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row220_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row222_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row222 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row222_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row223_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row223 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row223_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row224_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row224 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row224_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row225_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row225 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row225_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row226_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row226 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row226_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row227_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row227 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row227_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row228_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row228 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row228_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row229_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row229 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row229_sub
end ProofLab.Erdos1011N41
