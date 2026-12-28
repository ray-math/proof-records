import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind1Row217 : Erdos1011Row := ⟨[(2052, (1 : Int)), (1028, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row218 : Erdos1011Row := ⟨[(2053, (1 : Int)), (1029, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row219 : Erdos1011Row := ⟨[(2054, (1 : Int)), (1030, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row220 : Erdos1011Row := ⟨[(2056, (1 : Int)), (1032, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row221 : Erdos1011Row := ⟨[(2060, (1 : Int)), (1036, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row222 : Erdos1011Row := ⟨[(2068, (1 : Int)), (1044, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row223 : Erdos1011Row := ⟨[(2084, (1 : Int)), (1060, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row224 : Erdos1011Row := ⟨[(2085, (1 : Int)), (1061, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row225 : Erdos1011Row := ⟨[(2086, (1 : Int)), (1062, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row226 : Erdos1011Row := ⟨[(2088, (1 : Int)), (1064, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row227 : Erdos1011Row := ⟨[(2092, (1 : Int)), (1068, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row228 : Erdos1011Row := ⟨[(2100, (1 : Int)), (1076, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind1Row217,n41SharedConditionalS10A5L5R255J229T2Kind1Row218,n41SharedConditionalS10A5L5R255J229T2Kind1Row219,n41SharedConditionalS10A5L5R255J229T2Kind1Row220,n41SharedConditionalS10A5L5R255J229T2Kind1Row221,n41SharedConditionalS10A5L5R255J229T2Kind1Row222,n41SharedConditionalS10A5L5R255J229T2Kind1Row223,n41SharedConditionalS10A5L5R255J229T2Kind1Row224,n41SharedConditionalS10A5L5R255J229T2Kind1Row225,n41SharedConditionalS10A5L5R255J229T2Kind1Row226,n41SharedConditionalS10A5L5R255J229T2Kind1Row227,n41SharedConditionalS10A5L5R255J229T2Kind1Row228]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12_eq : n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 255)) [217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row217_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row217 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row217_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row218_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row218 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row218_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row219_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row219 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row219_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row220_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row220 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row220_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row221_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row221 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row221_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row222_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row222 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row222_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row223_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row223 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row223_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row224_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row224 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row224_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row225_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row225 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row225_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row226_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row226 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row226_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row227_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row227 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row227_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row228_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row228 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row228_sub
end ProofLab.Erdos1011N41
