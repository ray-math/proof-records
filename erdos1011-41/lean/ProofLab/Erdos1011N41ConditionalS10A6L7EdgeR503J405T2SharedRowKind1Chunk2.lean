import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row47 : Erdos1011Row := ⟨[(1669, (1 : Int)), (645, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row49 : Erdos1011Row := ⟨[(1672, (1 : Int)), (648, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row50 : Erdos1011Row := ⟨[(1673, (1 : Int)), (649, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row52 : Erdos1011Row := ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row56 : Erdos1011Row := ⟨[(1704, (1 : Int)), (680, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row57 : Erdos1011Row := ⟨[(1708, (1 : Int)), (684, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row58 : Erdos1011Row := ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row59 : Erdos1011Row := ⟨[(1716, (1 : Int)), (692, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row60 : Erdos1011Row := ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row61 : Erdos1011Row := ⟨[(1720, (1 : Int)), (696, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row67 : Erdos1011Row := ⟨[(1772, (1 : Int)), (748, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row68 : Erdos1011Row := ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row47,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row49,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row50,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row52,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row56,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row57,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row58,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row59,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row60,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row61,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row67,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row68]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2 = erdos1011LPSelectRows (coverPreRows 10 7 503 2 (erdos1011CapUniverse 10 7 6) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 6 503)) [47, 49, 50, 52, 56, 57, 58, 59, 60, 61, 67, 68] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row47_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row47 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row47_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row49_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row49 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row49_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row50_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row50 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row50_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row52_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row52 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row52_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row56_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row56 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row56_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row57_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row57 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row57_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row58_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row58 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row58_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row59_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row59 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row59_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row60_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row60 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row60_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row61_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row61 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row61_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row67_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row67 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row67_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row68_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row68 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row68_sub
end ProofLab.Erdos1011N41
