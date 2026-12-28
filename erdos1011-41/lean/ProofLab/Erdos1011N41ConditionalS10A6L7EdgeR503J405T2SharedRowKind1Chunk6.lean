import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row122 : Erdos1011Row := ⟨[(2022, (1 : Int)), (998, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row125 : Erdos1011Row := ⟨[(2028, (1 : Int)), (1004, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row126 : Erdos1011Row := ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row127 : Erdos1011Row := ⟨[(2030, (1 : Int)), (1006, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row130 : Erdos1011Row := ⟨[(2038, (1 : Int)), (1014, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row133 : Erdos1011Row := ⟨[(2052, (1 : Int)), (1028, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row134 : Erdos1011Row := ⟨[(2053, (1 : Int)), (1029, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row135 : Erdos1011Row := ⟨[(2054, (1 : Int)), (1030, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row136 : Erdos1011Row := ⟨[(2056, (1 : Int)), (1032, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row137 : Erdos1011Row := ⟨[(2057, (1 : Int)), (1033, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row138 : Erdos1011Row := ⟨[(2060, (1 : Int)), (1036, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row139 : Erdos1011Row := ⟨[(2061, (1 : Int)), (1037, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row122,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row125,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row126,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row127,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row130,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row133,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row134,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row135,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row136,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row137,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row138,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row139]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6 = erdos1011LPSelectRows (coverPreRows 10 7 503 2 (erdos1011CapUniverse 10 7 6) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 6 503)) [122, 125, 126, 127, 130, 133, 134, 135, 136, 137, 138, 139] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row122_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row122 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row122_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row125_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row125 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row125_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row126_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row126 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row126_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row127_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row127 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row127_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row130_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row130 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row130_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row133_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row133 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row133_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row134_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row134 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row134_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row135_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row135 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row135_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row136_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row136 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row136_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row137_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row137 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row137_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row138_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row138 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row138_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row139_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row139 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row139_sub
end ProofLab.Erdos1011N41
